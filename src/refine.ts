// Partial proofs written by a language model (--refine).
//
// Canonical finds a term when the goal is a few steps away, and has no plan
// when it is not: which variable the induction is on, which lemma to rewrite
// with. In Lean, Canonical's `refine` hands that part to the user, who
// writes the next step of the proof and leaves the rest to the search. Here
// a model writes it: for a hole the search left open it answers with a term
// that may have ?TODO holes of its own, bend2 checks the term, the search
// fills its holes, and what bend2 refused or the search left open goes back
// to the model for another answer.
//
// This file has the words: what the model is told of the hole, and how its
// answer is read. The loop is Solver.refine in solve.ts, the model itself
// in model.ts. Nothing of the model's is trusted: a term is kept only when
// bend2 checks the file with it, as for every term of the search.

import * as fs from "node:fs";

import { TODO } from "./holes.ts";

export const HOLE = "?HOLE";

// a file of more bytes than this is not given to the model whole: of it,
// the declarations next to the hole up to NEAR_MOST bytes (what stands next
// to a lemma is most often proved the way it is), and the ones named around
// the hole
const FILE_MOST = 200_000;
const NEAR_MOST = 60_000;
// the files it imports are given whole up to this many bytes together, and
// Base by the defs named around the hole up to this many
const IMPORTS_MOST = 120_000;
const BLOCKS_MOST = 24_000;
// of a message of bend2's
const ERROR_MOST = 4000;

let PRIMER: string | null = null;

export function primer(): string {
  PRIMER ??= fs.readFileSync(new URL("./primer.md", import.meta.url), "utf8").trim();
  return PRIMER;
}

// The declarations of a file: each def, type and law with the lines under
// it, by name (a law and the def that proves it share one).
type Block = { name: string; at: number; text: string };

function blocks_of(text: string): Block[] {
  const out: Block[] = [];
  let cur: { name: string; at: number; lines: string[] } | null = null;
  const close = (): void => {
    if (cur !== null) {
      while (cur.lines.length > 0 && cur.lines[cur.lines.length - 1].trim() === "") {
        cur.lines.pop();
      }
      out.push({ name: cur.name, at: cur.at, text: cur.lines.join("\n") });
      cur = null;
    }
  };
  let at = 0;
  for (const line of text.split("\n")) {
    const m = /^(?:@unsafe\s+)?(?:def|type|law)\s+([A-Za-z_][A-Za-z0-9_.]*)/.exec(line);
    if (m !== null) {
      close();
      cur = { name: m[1], at, lines: [line] };
    } else if (cur !== null && (line === "" || line.startsWith(" "))) {
      cur.lines.push(line);
    } else {
      // a comment or anything else at the margin ends the declaration
      close();
    }
    at += line.length + 1;
  }
  close();
  return out;
}

function words(text: string): string[] {
  return text.match(/[A-Za-z_][A-Za-z0-9_.]*/g) ?? [];
}

// The declarations of `shown` that `seeds` names, and the ones those name,
// three deep, within `most` bytes: in the order of their file. A name is
// looked up as written and without what is before each of its dots (the
// alias a file is imported under). `through` are declarations that are not
// shown, only read for the names in them (the hole's own file, given whole).
function named(shown: Block[], through: Block[], seeds: string, always: string[], most: number): { text: string; all: boolean; taken: Set<Block> } {
  const by = new Map<string, Array<Block & { show: boolean }>>();
  for (const [bs, show] of [[shown, true], [through, false]] as const) {
    for (const b of bs) {
      by.set(b.name, (by.get(b.name) ?? []).concat([{ ...b, show }]));
    }
  }
  const taken = new Set<Block>();
  const seen = new Set<string>();
  let size = 0;
  let all = true;
  let front: string[] = always.concat(words(seeds));
  for (let depth = 0; depth < 3 && front.length > 0; depth++) {
    const next: string[] = [];
    for (const w of front) {
      for (let k = w; ; k = k.slice(k.indexOf(".") + 1)) {
        if (!seen.has(k)) {
          seen.add(k);
          for (const b of by.get(k) ?? []) {
            if (b.show) {
              if (size + b.text.length > most) {
                all = false;
                continue;
              }
              size += b.text.length;
              taken.add(b);
            }
            next.push(...words(b.text));
          }
        }
        if (!k.includes(".")) {
          break;
        }
      }
    }
    front = next;
  }
  const text = [...taken].sort((a, b) => a.at - b.at).map((b) => b.text).join("\n\n");
  return { text, all, taken };
}

// Of a file too long to give whole: its head (the imports), the declaration
// with the hole and the ones next to it, two above for one below, and of the
// rest the ones named around the hole, in the order of the file.
function part(text: string, mine: Block[], seeds: string): string {
  const at = text.indexOf(HOLE);
  let own = mine.findIndex((b, i) => b.at <= at && (i + 1 === mine.length || mine[i + 1].at > at));
  if (own < 0) {
    own = 0;
  }
  const near = new Set<Block>(mine.length === 0 ? [] : [mine[own]]);
  let size = mine.length === 0 ? 0 : mine[own].text.length;
  for (let up = own - 1, down = own + 1, turn = 0; up >= 0 || down < mine.length; turn++) {
    const below = up < 0 || (down < mine.length && turn % 3 === 2);
    const b = below ? mine[down++] : mine[up--];
    if (size + b.text.length > NEAR_MOST) {
      break;
    }
    size += b.text.length;
    near.add(b);
  }
  const far = named(mine.filter((b) => !near.has(b)), [...near], seeds, [], BLOCKS_MOST).taken;
  const head = mine.length === 0 ? text : text.slice(0, mine[0].at);
  let out = cut(head.trimEnd(), ERROR_MOST);
  let gap = 0;
  for (const b of mine) {
    if (near.has(b) || [...far].some((t) => t.at === b.at)) {
      out += (gap === 0 ? "\n\n" : "\n\n# ... (" + String(gap) + " declaration" + (gap === 1 ? "" : "s") + " not shown)\n\n") + b.text;
      gap = 0;
    } else {
      gap += 1;
    }
  }
  return out + (gap === 0 ? "" : "\n\n# ... (" + String(gap) + " declaration" + (gap === 1 ? "" : "s") + " not shown)");
}

export type HoleWords = {
  goal: string | null;        // null: too deep to print
  scope: string[];            // the variables that can be written, each with its mark and type
  match: string[] | null;     // the variables a match here may take; null: the hole is not a statement
};

function hole_show(h: HoleWords): string {
  return "bend2 expects a term of type\n\n    " + (h.goal ?? "(a type too deep to print)") + "\n\n"
    + (h.scope.length === 0 ? "with nothing in scope." : "with in scope\n\n" + h.scope.map((s) => "    " + s).join("\n")) + "\n\n"
    + (h.match === null ? "The hole stands inside an expression, so no match can be written at it."
      : h.match.length === 0 ? "No variable can be matched on at the hole."
        : "A match at the hole may take: " + h.match.join(", ") + ". (A match on one of them rules out a later match on the ones listed before it.)");
}

// What the model is told first: the file with the hole marked, the files it
// imports, the declarations of Base named around the hole, and the hole as
// bend2 states it.
export function ask_first(a: {
  name: string; text: string; def: string | null;
  others: Array<{ name: string; text: string }>;
  base: string;
  hole: HoleWords;
  why: string;
}): string {
  const mine = blocks_of(a.text);
  const seeds = [a.hole.goal ?? "", ...a.hole.scope, ...mine.filter((b) => b.name === a.def).map((b) => b.text)].join("\n");
  const long = a.text.length > FILE_MOST;
  const shown = long ? part(a.text, mine, seeds) : a.text.trimEnd();
  let out = "The file `" + a.name + "`. The hole to fill is written `" + HOLE + "`"
    + (shown.includes(TODO) ? "; each `" + TODO + "` is another hole of the file, which is not yours to fill" : "") + "."
    + (long ? " The file is long (" + String(Math.round(a.text.length / 1000)) + " kB), so not all of it is shown: the declarations next to the hole, and the ones named around it."
      + " A line `# ... (N declarations not shown)` stands where some are left out; they are there, and what you know of them by name can be used." : "")
    + "\n\n```bend\n" + shown + "\n```\n\n";
  const whole = a.others.reduce((n, o) => n + o.text.length, 0) <= IMPORTS_MOST;
  for (const o of a.others) {
    if (whole) {
      out += "The file `" + o.name + "`, which it imports:\n\n```bend\n" + o.text.trimEnd() + "\n```\n\n";
    } else {
      const part = named(blocks_of(o.text), mine, seeds, [], BLOCKS_MOST);
      if (part.text !== "") {
        out += "From the file `" + o.name + "`, which it imports, only the declarations named around the hole (the file is long):\n\n```bend\n" + part.text + "\n```\n\n";
      }
    }
  }
  const base = named(blocks_of(a.base), mine.concat(a.others.flatMap((o) => blocks_of(o.text))), seeds,
    ["Equal.sym", "Equal.trans", "Equal.cong", "Empty.absurd"], BLOCKS_MOST);
  out += "From Base, the prelude every file imports, the declarations named around the hole" + (base.all ? "" : " (not all of them: there are many)")
    + ". Base has more, under names that follow the same scheme.\n\n```bend\n" + base.text + "\n```\n\n";
  out += "At `" + HOLE + "`" + (a.def === null ? "" : ", in `" + a.def + "`,") + " " + hole_show(a.hole) + "\n\n"
    + "The search at this hole: " + a.why + ".\n\n"
    + "Answer with the term for `" + HOLE + "`.";
  return out;
}

function cut(text: string, most: number): string {
  return text.length <= most ? text : text.slice(0, most) + "\n... (" + String(text.length - most) + " more characters, cut)";
}

// bend2 refused the answer
export function ask_refused(fail: string | null): string {
  return "bend2 refuses that term at `" + HOLE + "`. Its message:\n\n```\n" + cut((fail ?? "(no message)").trim(), ERROR_MOST) + "\n```\n\n"
    + "Answer with a corrected term for `" + HOLE + "`: the whole term again, in one fenced block.";
}

// the answer could not be read as a term
export function ask_again(why: string): string {
  return "That answer could not be used: " + why + ".\n\nAnswer with the term for `" + HOLE + "` in one fenced block.";
}

export type Open = { hole: HoleWords | null; why: string };

// bend2 took the answer and the search left some of its holes open: the
// proof as it stands, with what the search filled written in, and each open
// hole as bend2 states it.
// (`alone`: no search was run on them, and none will be)
export function ask_open(text: string, holes: number, open: Open[], alone: boolean): string {
  let out = (alone ? "bend2 accepts that term, but it has " + String(holes) + " hole" + (holes === 1 ? "" : "s") + ", and nothing fills a hole in this run. The term"
    : "bend2 accepts that term. The search filled " + String(holes - open.length) + " of its " + String(holes) + " hole" + (holes === 1 ? "" : "s")
      + ". The proof as it stands, with what the search found written in") + ":\n\n```bend\n" + text + "\n```\n\n"
    + (open.length === 1 ? "The hole still open" : "The " + String(open.length) + " holes still open, in order") + ":\n\n";
  open.forEach((o, i) => {
    out += "Open hole " + String(i + 1) + ". " + (o.hole === null ? "" : "Here " + hole_show(o.hole) + "\n\n") + o.why + "\n\n";
  });
  out += "Answer with a term for the whole of `" + HOLE + "` again, in one fenced block: keep what stands and "
    + (alone ? "write a term in place of each hole, with no `" + TODO + "` left" : "write the next steps of the open holes (smaller steps, each with its own `" + TODO + "`)")
    + ", or take another route where a goal cannot be proved.";
  return out;
}

// The term of an answer, placed for a hole at column `pad` (its later lines
// are indented by `pad`), or why the answer is not one.
//
// `said`: what the model wrote under its term, cut to a few lines: the lemma
// it finds missing, when it does. It is shown with a hole not filled and
// has no other use.
export function reply_term(reply: string, pad: number): { ok: true; term: string; said: string } | { ok: false; why: string } {
  const fences = [...reply.replace(/\r/g, "").matchAll(/```[^\n`]*\n([\s\S]*?)```/g)];
  if (fences.length === 0) {
    return { ok: false, why: "it has no fenced code block" };
  }
  const last = fences[fences.length - 1];
  const after = reply.replace(/\r/g, "").slice((last.index ?? 0) + last[0].length).replace(/\s+/g, " ").trim();
  const said = after.length <= 300 ? after : after.slice(0, 300) + " ...";
  const lines = fences[fences.length - 1][1].split("\n").map((l) => l.trimEnd());
  while (lines.length > 0 && lines[0] === "") {
    lines.shift();
  }
  while (lines.length > 0 && lines[lines.length - 1] === "") {
    lines.pop();
  }
  if (lines.length === 0) {
    return { ok: false, why: "its code block is empty" };
  }
  if (lines.some((l) => /^\s*\t/.test(l))) {
    return { ok: false, why: "it is indented with tabs (Bend is indented with spaces)" };
  }
  const margin = Math.min(...lines.filter((l) => l !== "").map((l) => l.length - l.trimStart().length));
  const body = lines.map((l) => l.slice(margin));
  if (body[0].startsWith(" ")) {
    return { ok: false, why: "its first line is indented more than a later one" };
  }
  // the term is spliced in where the hole was: it may not end the def it
  // is in and start another
  const decl = body.find((l) => /^(def|type|law|import)\s|^@/.test(l));
  if (decl !== undefined) {
    return { ok: false, why: "it declares something (`" + decl + "`): the term replaces the hole and nothing else" };
  }
  const text = body.join("\n");
  // only ?TODO is a hole (outside comments and literals)
  for (let i = 0; i < text.length; i++) {
    const c = text[i];
    if (c === "#") {
      while (i < text.length && text[i] !== "\n") {
        i += 1;
      }
    } else if (c === "\"" || c === "'") {
      for (i += 1; i < text.length && text[i] !== c && text[i] !== "\n"; i++) {
        if (text[i] === "\\") {
          i += 1;
        }
      }
    } else if (c === "?" && !(text.startsWith(TODO, i) && !/[A-Za-z0-9_.]/.test(text[i + TODO.length] ?? ""))) {
      return { ok: false, why: "it has `" + (/^\?[A-Za-z0-9_.]*/.exec(text.slice(i)) as RegExpExecArray)[0] + "`: only `" + TODO + "` is a hole" };
    }
  }
  return { ok: true, said, term: body.map((l, i) => i === 0 || l === "" ? l : " ".repeat(pad) + l).join("\n") };
}
