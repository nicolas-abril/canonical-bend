// Bend 2 as a library: bend2/bend.ts (the parser, the theory and the checker
// of bendlang/bend) is imported as it is, so every term this tool reads or
// writes is a bend2 term, parsed, normalized, compared and printed by bend2.
//
// The directory holding bend.ts and base.bend is, in order: --bend2 DIR,
// $BEND2_DIR, vendor/bend2 (fetched by scripts/fetch-bend.sh at the commit in
// vendor/bend2.rev).

import * as fs from "node:fs";
import * as path from "node:path";
import * as url from "node:url";

import type * as BendT from "../vendor/bend2/bend.ts";

export type Bend = typeof BendT;
export type HTerm = BendT.HTerm;
export type LTerm = BendT.LTerm;
export type Book = BendT.Book;
export type Err = BendT.Err;
export type Name = BendT.Name;
export type Quant = BendT.Quant;
export type Def = BendT.Def;
export type ADT = BendT.ADT;
export type Ctr = BendT.Ctr;
export type TLD = BendT.TLD;
export type File = BendT.File;
export type Ctx = BendT.Ctx;
export type CtxAnn = BendT.Ann;

export const ROOT = path.resolve(url.fileURLToPath(new URL(".", import.meta.url)), "..");

// The bend2 module. Set once by bend_load, before anything else runs.
export let B: Bend;

export async function bend_load(dir?: string): Promise<string> {
  const at = path.resolve(dir ?? process.env.BEND2_DIR ?? path.join(ROOT, "vendor", "bend2"));
  for (const f of ["bend.ts", "base.bend"]) {
    if (!fs.existsSync(path.join(at, f))) {
      throw "canonical-bend: no " + f + " in " + at + "\n"
        + "Run scripts/fetch-bend.sh, or point --bend2 (or $BEND2_DIR) at the bend2/ directory of a bendlang/bend checkout.";
    }
  }
  B = await import(path.join(at, "bend.ts"));
  return at;
}

// A copy of a checked book that a new file can be loaded into (bend2's own
// CLI seeds a book with Base the same way).
export function book_seed(base: Book): Book {
  const book = B.book_nil();
  for (const k of Object.keys(base.tlds)) {
    book.tlds[k] = { ...base.tlds[k] };
  }
  Object.assign(book.ctrs, base.ctrs);
  for (const k of Object.keys(base.tmps)) {
    book.tmps[k] = new Map(base.tmps[k]);
  }
  book.order.push(...base.order);
  return book;
}

export function is_err(e: unknown): e is Err {
  return typeof e === "object" && e !== null && (e as Err).$ === "Err";
}
