// The files under work: the entry file and the local files it imports,
// copied to a scratch directory in the same layout (bend2 names a file's
// namespace by its path from the entry's directory), where candidates are
// spliced in and bend2 checks the entry in-process. The originals are
// written by main.ts, with the holes that were filled.

import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { B, book_seed, is_err, type Book, type Err, type Name, type TLD } from "./bend.ts";

// A check of the entry file: the book as bend2 left it (at an error, the
// defs before the failing one have their bodies and the rest are declared),
// the declarations with their bodies as parsed, and the first error.
export type Checked = {
  book: Book;
  tlds: Record<Name, TLD>;
  err: Err | null;
  fail: string | null;
};

let BASE: Book | null = null;

async function base_book(): Promise<Book> {
  if (BASE === null) {
    const book = B.book_nil();
    await B.book_load(book, B.BASE_BEND, "", new Map());
    B.book_valid(book);
    BASE = book;
  }
  return BASE;
}

// the local files a file imports, as bend2 reads its leading import lines
function imports(file: string, text: string): string[] {
  const out: string[] = [];
  for (const raw of text.split("\n")) {
    const line = raw.trim();
    if (line === "" || line.startsWith("#")) {
      continue;
    }
    const m = /^import\s+(\S+)\s+as\s+[A-Za-z_]\w*\s*(?:#.*)?$/.exec(line);
    if (m === null) {
      if (/^import(\s|$)/.test(line)) {
        continue;
      }
      break;
    }
    if (/^0x[0-9a-f]+\//.test(m[1]) || /^[^/]*@[^/]*\//.test(m[1])) {
      continue;
    }
    const at = path.posix.resolve(path.dirname(file), path.posix.normalize(m[1]));
    if (fs.existsSync(at)) {
      out.push(fs.realpathSync(at));
    }
  }
  return out;
}

export class Workspace {
  // the original paths, dependencies first, the entry last
  readonly files: string[] = [];
  private readonly text = new Map<string, string>();
  private readonly copy = new Map<string, string>();
  private readonly dir: string;
  private readonly entry: string;
  checks = 0;

  private constructor(private readonly base: Book, entry: string) {
    this.entry = fs.realpathSync(entry);
    const visit = (file: string, path_: string[]): void => {
      if (this.text.has(file) || path_.includes(file)) {
        return;
      }
      const text = fs.readFileSync(file, "utf8");
      for (const dep of imports(file, text)) {
        visit(dep, path_.concat([file]));
      }
      this.text.set(file, text);
      this.files.push(file);
    };
    visit(this.entry, []);
    let root = path.dirname(this.entry);
    while (!this.files.every((f) => f.startsWith(root + path.sep))) {
      root = path.dirname(root);
    }
    this.dir = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "canonical-bend-")));
    for (const f of this.files) {
      const to = path.join(this.dir, path.relative(root, f));
      fs.mkdirSync(path.dirname(to), { recursive: true });
      fs.writeFileSync(to, this.text.get(f) as string);
      this.copy.set(f, to);
    }
  }

  static async open(entry: string): Promise<Workspace> {
    return new Workspace(await base_book(), entry);
  }

  get(file: string): string {
    return this.text.get(file) as string;
  }

  set(file: string, text: string): void {
    if (this.text.get(file) !== text) {
      this.text.set(file, text);
      fs.writeFileSync(this.copy.get(file) as string, text);
    }
  }

  // Checks the entry file with `file` reading as `text`, then puts the
  // file's text back.
  async check_with(file: string, text: string): Promise<Checked> {
    const old = this.get(file);
    this.set(file, text);
    try {
      return await this.check();
    } finally {
      this.set(file, old);
    }
  }

  async check(): Promise<Checked> {
    this.checks += 1;
    const book = book_seed(this.base);
    const seen = new Map<string, string | null>([[B.BASE_BEND, ""]]);
    let tlds = book.tlds;
    try {
      await B.book_load(book, this.copy.get(this.entry) as string, "", seen);
      tlds = book.tlds;
      B.book_valid(book, this.base.order.length);
      return { book, tlds, err: null, fail: null };
    } catch (e) {
      if (is_err(e)) {
        // printing an error normalizes its terms, which can be too deep (a
        // hypothesis with Nat.pow(2n, 32n) in it, written out in successors
        // until the stack ends) and costs a second and a gigabyte on the
        // way: the text is made when it is read, which for most checks of a
        // search is never
        let fail: string | undefined;
        return {
          book, tlds, err: e,
          get fail(): string {
            if (fail === undefined) {
              try {
                fail = B.err_show(e);
              } catch (x) {
                if (!(x instanceof RangeError)) {
                  throw x;
                }
                fail = "Error: bend2 stops here, at a term too deep to print";
              }
            }
            return fail;
          },
        };
      }
      if (e instanceof RangeError) {
        return { book, tlds, err: null, fail: "bend2 ran out of stack checking the file" };
      }
      if (typeof e === "string") {
        return { book, tlds, err: null, fail: e };
      }
      throw e;
    }
  }

  close(): void {
    fs.rmSync(this.dir, { recursive: true, force: true });
  }
}
