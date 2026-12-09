#!/usr/bin/env bun
// canonical-bend: fills the ?TODO holes of a Bend 2 file, and of the local
// files it imports, with terms found by Canonical and accepted by bend2's
// checker, and writes the files back. Says how each hole was filled, or why
// it was not.

import * as fs from "node:fs";
import * as path from "node:path";

import { bend_load } from "./bend.ts";
import { engine_path } from "./engine.ts";
import { TODO, hole_def, holes_scan, line_col } from "./holes.ts";
import { MODEL, model_open, type Via } from "./model.ts";
import { Solver, type How, type Reason, type Report, type SolveOptions } from "./solve.ts";
import { Workspace } from "./workspace.ts";

const USAGE = `usage: canonical-bend FILE.bend [options]

Fills each ?TODO of FILE.bend, and of the local files it imports, with a term
found by Canonical and accepted by bend2, and writes the files back with their
holes filled. Says how each hole was filled, or why it was not.

  --dry-run, -n      write nothing: show what would change, as a diff
  --no-deps          only the holes of FILE.bend, not of the files it imports
  --out PATH         write the filled FILE.bend to PATH and leave FILE.bend as
                     it is (the files it imports are then not filled either)
  --hole NAME        only the holes of the def NAME, or the hole at line NAME
                     (or LINE:COL); may be repeated
  --timeout SECONDS  time for each hole (default 30)
  --count N          candidates checked by bend2 per search (default 16)
  --premise NAME     a def the search may also use; may be repeated
  --only-premises    use only the defs the goal names and the --premise ones
  --no-pairs         no case splits on two variables at once
  --no-narrow        no search with only the defs the goal names before the
                     one with every def of the file
  --split-depth N    nested case splits (default 2; 0 for none)
  --no-linear        do not have Canonical count uses: it then proposes terms
                     that use a variable more often than bend2 allows, and
                     bend2 refuses them one by one
  --no-simp          no rewriting of an equation's sides with the equations
                     at hand (premises, hypotheses, induction hypotheses)
  --no-forward       no steps on the hypotheses before the search: opening
                     the ones with one constructor, the consequences of an
                     equation between constructors, substitution
  --no-side-goals    a lemma's equation hypotheses are not left as holes of
                     their own: the search writes their proofs out itself
  --refine           for a hole the search leaves open, ask a language model
                     (Claude) for a partial proof: a term for the hole with
                     ?TODOs of its own, which bend2 checks and the search
                     fills; what bend2 refuses or the search leaves goes back
                     to the model for its next answer. This sends the file,
                     the files it imports and the goals to Anthropic.
  --refine-rounds N  answers asked of the model per hole (default 3)
  --refine-model ID  the model (default ${MODEL})
  --refine-via HOW   api: the Anthropic API, with the credentials the SDK
                     finds (ANTHROPIC_API_KEY, or \`ant auth login\`); claude:
                     the claude command of Claude Code, with its login
                     (default: api if a key is set, else claude if installed)
  --refine-alone     --refine with no search at all: the hole goes to the model
                     as it is, and its term has to be whole. For measuring
                     what the search adds
  --partial          with --refine: a hole that is still not filled is
                     replaced by the best partial proof bend2 accepts, its
                     open steps left as ?TODO
  --json             the report as JSON
  --verbose          the searches, on stderr
  --dump DIR         write every problem given to Canonical to DIR, as JSON
  --bend2 DIR        the bend2/ directory of a bendlang/bend checkout
                     (default $BEND2_DIR, then vendor/bend2)
  --engine PATH      the canonical-engine binary
                     (default $CANONICAL_ENGINE, then engine/target/release)
  --threads N        Canonical's threads, per search (default 4)
  --max-mem MB       Canonical's memory, per search (default 2048)
  --no-ai            without Canonical's learned heuristic (on by default, as
                     in the Lean tactic; it comes in a second into a search)

Exits 0 when every hole asked for is filled, 1 when one is not, 2 on misuse.`;

type Args = {
  file: string;
  holes: string[];
  dry: boolean;
  deps: boolean;
  out: string | null;
  json: boolean;
  refine: { on: boolean; rounds: number; model: string; via: Via; alone: boolean };
  partial: boolean;
  bend2: string | undefined;
  engine: string | undefined;
  solve: Omit<SolveOptions, "engine" | "refine"> & { threads: number; max_mem: number; ai: boolean };
};

class Misuse {
  constructor(readonly why: string) {}
}

function args_parse(argv: string[]): Args {
  const a: Args = {
    file: "", holes: [], dry: false, deps: true, out: null, json: false, bend2: undefined, engine: undefined,
    refine: { on: false, rounds: 3, model: MODEL, via: "auto", alone: false }, partial: false,
    solve: {
      premises: [], only_premises: false, linear: true, avoid: new Set(), simp: true, forward: true, side: true, narrow: true, timeout: 30, count: 16, pairs: true, split_depth: 2,
      verbose: false, dump: null, threads: 4, max_mem: 2048, ai: true,
    },
  };
  const files: string[] = [];
  for (let i = 0; i < argv.length; i++) {
    const flag = argv[i];
    const value = (): string => {
      if (i + 1 >= argv.length) {
        throw new Misuse(flag + " needs a value");
      }
      return argv[++i];
    };
    const number = (min: number, int: boolean): number => {
      const v = value();
      const n = Number(v);
      if (v.trim() === "" || !Number.isFinite(n) || n < min || (int && !Number.isInteger(n))) {
        throw new Misuse(flag + " " + v + ": expected " + (int ? "a whole number" : "a number") + " of at least " + String(min));
      }
      return n;
    };
    switch (flag) {
      case "-h": case "--help": process.stdout.write(USAGE + "\n"); process.exit(0);
      case "--hole": a.holes.push(value()); break;
      case "--timeout": a.solve.timeout = number(0.1, false); break;
      case "--count": a.solve.count = number(1, true); break;
      case "--premise": a.solve.premises.push(value()); break;
      case "--only-premises": a.solve.only_premises = true; break;
      case "--no-pairs": a.solve.pairs = false; break;
      case "--no-narrow": a.solve.narrow = false; break;
      case "--split-depth": a.solve.split_depth = number(0, true); break;
      case "--no-linear": a.solve.linear = false; break;
      case "--no-simp": a.solve.simp = false; break;
      case "--no-forward": a.solve.forward = false; break;
      case "--no-side-goals": a.solve.side = false; break;
      case "-n": case "--dry-run": a.dry = true; break;
      case "--no-deps": a.deps = false; break;
      // what --in-place asked for is what is done without it
      case "--in-place": break;
      case "--out": a.out = value(); a.deps = false; break;
      case "--json": a.json = true; break;
      case "--refine": a.refine.on = true; break;
      case "--refine-alone": a.refine.on = true; a.refine.alone = true; break;
      case "--refine-rounds": a.refine.rounds = number(1, true); break;
      case "--refine-model": a.refine.model = value(); break;
      case "--refine-via": {
        const v = value();
        if (v !== "api" && v !== "claude") {
          throw new Misuse("--refine-via " + v + ": expected api or claude");
        }
        a.refine.via = v;
        break;
      }
      case "--partial": a.partial = true; break;
      case "--verbose": a.solve.verbose = true; break;
      case "--dump": a.solve.dump = value(); break;
      case "--bend2": a.bend2 = value(); break;
      case "--engine": a.engine = value(); break;
      case "--threads": a.solve.threads = number(1, true); break;
      case "--max-mem": a.solve.max_mem = number(64, true); break;
      case "--ai": a.solve.ai = true; break;
      case "--no-ai": a.solve.ai = false; break;
      default: {
        if (flag.startsWith("-")) {
          throw new Misuse("unknown option " + flag);
        }
        files.push(flag);
      }
    }
  }
  if (files.length !== 1) {
    throw new Misuse(files.length === 0 ? "no file given" : "one file at a time (its imports are filled with it)");
  }
  if (a.dry && a.out !== null) {
    throw new Misuse("--dry-run and --out are exclusive");
  }
  if (a.partial && !a.refine.on) {
    throw new Misuse("--partial is for --refine: the partial proofs are the model's");
  }
  a.file = files[0];
  if (!fs.existsSync(a.file) || !fs.statSync(a.file).isFile()) {
    throw new Misuse(a.file + " is not a file");
  }
  return a;
}

// `rests`: the defs a fill uses that still have a hole when the run ends.
// `wrote`: the hole was replaced by its partial proof (--partial).
type Row = Report & { file: string; line: number; col: number; def: string | null; rests: string[]; wrote: boolean };

function wanted(holes: string[], def: string | null, line: number, col: number): boolean {
  return holes.length === 0 || holes.some((h) => h === def || h === String(line) || h === String(line) + ":" + String(col));
}

const HOW: Record<How, string> = {
  evaluation: "evaluation",
  rewriting: "matches and rewriting, with no search",
  search: "search",
  refinement: "a model's partial proof and search",
};

// why a hole was not filled, in the order of the summary: the words for it,
// and what can be done about it
const REASONS: Array<[Reason, string, (a: Args) => string]> = [
  ["false", "the statement is false", () => "its def's statement fails at the instance shown with the hole: no proof exists"],
  ["timeout", "time ran out", (a) => "the search was still going after " + String(a.solve.timeout)
    + "s: a longer --timeout may do it, or the lemma the proof needs given as a --premise"],
  ["exhausted", "nothing in the search space", () => "every term that can be built there was tried: the goal is false, or it needs"
    + " a def that is not in reach (--premise NAME) or more nested matches (--split-depth)"],
  ["refused", "bend2 refused every term found", () => "the terms have the goal's type as Canonical reads it, and bend2 says no: its last message is with the hole"],
  ["no goal", "no goal", () => "the hole sits where bend2 infers a type: annotate it"],
  ["unsupported", "goal not translated", () => "the goal has something bend2 cannot evaluate, or that has no translation to Canonical"],
  ["unreached", "bend2 stops before the hole", () => "the file fails before the hole is checked: that error comes first"],
];

function reason_words(r: Reason | null): string {
  return REASONS.find((x) => x[0] === r)?.[1] ?? "not found";
}

function count(n: number, one: string): string {
  return String(n) + " " + one + (n === 1 ? "" : (one.endsWith("ch") ? "es" : "s"));
}

function row_place(r: Row): string {
  return r.file + ":" + String(r.line) + ":" + String(r.col) + (r.def === null ? "" : " in " + r.def);
}

// `same`: where the row's message was shown already, for a file that fails
// before several of its holes.
function row_show(r: Row, same: string | null = null): string {
  let out = row_place(r) + ": " + (r.how !== null ? "filled by " + HOW[r.how] : "NOT FILLED, " + reason_words(r.reason))
    + " (" + r.seconds.toFixed(2) + "s" + (r.searches === 0 ? "" : ", " + count(r.searches, "search") + ", "
      + count(r.candidates, "candidate") + ", " + count(r.steps, "step")) + (r.asks === 0 ? "" : ", " + count(r.asks, "answer") + " of the model") + ")";
  // a term's later lines are indented for the hole's column
  const pad = " ".repeat(r.col - 1);
  const flat = (t: string): string => t.split("\n").map((l, i) => i > 0 && l.startsWith(pad) ? l.slice(pad.length) : l).join("\n");
  const term = r.term === null ? null : flat(r.term);
  const goal = r.term !== null || r.goal === null ? null : "goal: " + (r.goal.length > 600 ? r.goal.slice(0, 600) + " ..." : r.goal);
  // what came of the model's answers, and the partial proof they left
  const refine = r.refine === null ? null : r.refine + (r.partial === null ? "" : "; the partial proof bend2 accepts, "
    + count(holes_scan(r.partial).length, "hole") + " left" + (r.wrote ? ", put in the hole's place" : "") + ":\n" + flat(r.partial));
  for (const text of [term, goal, same === null ? r.message : "the error shown at " + same, refine]) {
    if (text !== null) {
      out += "\n" + text.split("\n").map((l) => "  " + l).join("\n");
    }
  }
  return out;
}

// The summary: how many holes were filled and how, and the ones that were
// not, by reason.
function summary_show(rows: Row[], a: Args, checks: number): string {
  const filled = rows.filter((r) => r.how !== null);
  const hows = (Object.keys(HOW) as How[]).map((h) => [h, filled.filter((r) => r.how === h).length] as const).filter((x) => x[1] > 0);
  let out = String(filled.length) + " of " + count(rows.length, "hole") + " filled"
    + (hows.length === 0 ? "" : " (" + hows.map(([h, n]) => String(n) + " by " + HOW[h].replace(/,.*/, "")).join(", ") + ")")
    + ", " + count(checks, "bend2 check");
  const resting = rows.filter((r) => r.rests.length > 0);
  if (resting.length > 0) {
    out += "\n" + String(resting.length) + " filled with a def that still has a hole, and holding only once that one is filled:"
      + resting.map((r) => "\n  " + row_place(r) + " uses " + r.rests.join(", ")).join("");
  }
  for (const [reason, words, hint] of REASONS) {
    const rs = rows.filter((r) => r.how === null && r.reason === reason);
    if (rs.length > 0) {
      out += "\n" + String(rs.length) + " not filled, " + words + ": " + hint(a) + rs.map((r) => "\n  " + row_place(r)).join("");
    }
  }
  const partial = rows.filter((r) => r.how === null && r.partial !== null);
  if (partial.length > 0) {
    out += "\n" + String(partial.length) + " of those not filled " + (partial.length === 1 ? "has" : "have") + " a partial proof of the model's that bend2 accepts"
      + (a.partial ? ", now in the hole's place with its open steps as ?TODO" : " (shown with the hole; --partial puts it in the hole's place)")
      + partial.map((r) => "\n  " + row_place(r)).join("");
  }
  return out;
}

// What filling changes in a file, as a unified diff: `fills` are the offsets
// of the ?TODOs filled, in the text as given, and their terms. Only a line
// with a filled hole changes (into as many lines as its terms have).
function diff_show(name: string, given: string, fills: Array<[number, string]>): string {
  const CONTEXT = 3;
  const old = given.split("\n");
  const lines = given.endsWith("\n") ? old.length - 1 : old.length;
  const starts: number[] = [0];
  for (const l of old) {
    starts.push(starts[starts.length - 1] + l.length + 1);
  }
  const changed = new Map<number, string[]>();
  let i = old.length - 1;
  for (const [off, term] of fills.slice().sort((x, y) => y[0] - x[0])) {
    while (starts[i] > off) {
      i -= 1;
    }
    const line = (changed.get(i) ?? [old[i]]).join("\n");
    changed.set(i, (line.slice(0, off - starts[i]) + term + line.slice(off - starts[i] + TODO.length)).split("\n"));
  }
  const at = [...changed.keys()].sort((x, y) => x - y);
  let out = "--- " + name + "\n+++ " + name + "\n";
  let shift = 0;
  for (let h = 0; h < at.length;) {
    let e = h;
    while (e + 1 < at.length && at[e + 1] - at[e] <= 2 * CONTEXT) {
      e += 1;
    }
    const lo = Math.max(0, at[h] - CONTEXT);
    const hi = Math.min(lines - 1, at[e] + CONTEXT);
    let body = "";
    let size = 0;
    for (let l = lo; l <= hi; l++) {
      const to = changed.get(l);
      if (to === undefined) {
        body += " " + old[l] + "\n";
        size += 1;
      } else {
        body += "-" + old[l] + "\n" + to.map((t) => "+" + t + "\n").join("");
        size += to.length;
      }
    }
    out += "@@ -" + String(lo + 1) + "," + String(hi - lo + 1) + " +" + String(lo + 1 + shift) + "," + String(size) + " @@\n" + body;
    shift += size - (hi - lo + 1);
    h = e + 1;
  }
  return out;
}

async function main(): Promise<number> {
  const a = args_parse(process.argv.slice(2));
  await bend_load(a.bend2);
  const { threads, max_mem, ai, ...rest } = a.solve;
  const log = (msg: string): void => {
    if (a.solve.verbose) {
      process.stderr.write(msg + "\n");
    }
  };
  const o: SolveOptions = {
    ...rest, engine: { bin: engine_path(a.engine), threads, max_mem, ai },
    refine: a.refine.on ? { model: model_open(a.refine.via, a.refine.model, log), rounds: a.refine.rounds, alone: a.refine.alone, down: null } : null,
  };

  const ws = await Workspace.open(a.file);
  const rows: Row[] = [];
  const entry = ws.files[ws.files.length - 1];
  // each file as it was given, the holes filled in it, and how it is on disk
  // as far as this run knows: a file someone else wrote to in the meantime
  // is left alone
  const given = new Map<string, string>(ws.files.map((f) => [f, ws.get(f)]));
  const fills = new Map<string, Array<[number, string]>>();
  const disk = new Map<string, string>(given);
  const written: string[] = [];
  const stale: string[] = [];
  const shown = new Map<string, string>();   // an error bend2 stops at, and the hole it was shown with
  const save = (file: string): void => {
    if (a.dry || a.out !== null || stale.includes(file)) {
      return;
    }
    let now: string | null = null;
    try {
      now = fs.readFileSync(file, "utf8");
    } catch {
      // gone: left alone too
    }
    if (now !== disk.get(file)) {
      stale.push(file);
      return;
    }
    fs.writeFileSync(file, ws.get(file));
    disk.set(file, ws.get(file));
    if (!written.includes(file)) {
      written.push(file);
    }
  };
  try {
    const rel = (file: string): string => {
      const r = path.relative(process.cwd(), file);
      return r === "" || r.startsWith("..") ? file : r;
    };
    let passed = 0;   // holes of the imported files, left by --no-deps
    for (const file of ws.files) {
      // holes are reported, and asked for, where they are in the file as it
      // was given: a fill has no ?TODO, so the nth hole stays the nth
      const text0 = given.get(file) as string;
      const offs = holes_scan(text0);
      if (!a.deps && file !== entry) {
        passed += offs.length;
        continue;
      }
      const places = offs.map((off) => ({ at: line_col(text0, off), def: hole_def(text0, off) }));
      let left = 0;   // holes passed over, and so still in the text
      for (let nth = 0; nth < places.length; nth++) {
        const text = ws.get(file);
        const off = holes_scan(text)[left];
        const { at: [line, col], def } = places[nth];
        if (off === undefined) {
          break;
        }
        if (!wanted(a.holes, def, line, col)) {
          left += 1;
          continue;
        }
        const report = await new Solver(ws, file, o).fill(text, off);
        const row: Row = { file: rel(file), line, col, def, rests: [], wrote: a.partial && report.term === null && report.partial !== null, ...report };
        rows.push(row);
        if (!a.json) {
          const same = row.reason === "unreached" && row.message !== null ? shown.get(row.message) ?? null : null;
          process.stdout.write(row_show(row, same) + "\n");
          if (row.reason === "unreached" && row.message !== null && same === null) {
            shown.set(row.message, row_place(row));
          }
        }
        if (report.term !== null) {
          ws.set(file, text.slice(0, off) + report.term + text.slice(off + TODO.length));
          fills.set(file, (fills.get(file) ?? []).concat([[offs[nth], report.term]]));
          // at once: a run that is stopped keeps what it has filled
          save(file);
        } else if (row.wrote && report.partial !== null) {
          // the hole is now the partial proof's holes: they are passed
          // over, and stay for the next run
          ws.set(file, text.slice(0, off) + report.partial + text.slice(off + TODO.length));
          fills.set(file, (fills.get(file) ?? []).concat([[offs[nth], report.partial]]));
          save(file);
          left += holes_scan(report.partial).length;
        } else {
          left += 1;
        }
      }
    }
    if (a.out !== null && fills.has(entry)) {
      fs.writeFileSync(a.out, ws.get(entry));
      written.push(a.out);
    }
    // A def with a hole is used by its type: a fill that calls one holds
    // only once that def is filled too. (A name of another file is written
    // with its alias in front.)
    for (const file of ws.files) {
      const text = ws.get(file);
      const open = new Set(holes_scan(text).map((off) => hole_def(text, off)).filter((d): d is string => d !== null));
      for (const r of rows) {
        const names: string[] = r.term === null ? [] : r.term.match(/[A-Za-z_][A-Za-z0-9_.]*/g) ?? [];
        for (const d of open) {
          const own = r.file === rel(file);
          if (!(own && r.def === d) && !r.rests.includes(d) && names.some((n) => own ? n === d : n.endsWith("." + d))) {
            r.rests.push(d);
          }
        }
      }
    }
    const filled = rows.filter((r) => r.status === "filled").length;
    const diff = !a.dry ? null : [...fills].map(([f, fs_]) => diff_show(rel(f), given.get(f) as string, fs_)).join("");
    if (a.json) {
      process.stdout.write(JSON.stringify({
        holes: rows, filled, checks: ws.checks, written: written.map(rel), unwritten: stale.map(rel), ...(diff === null ? {} : { diff }),
      }, null, 2) + "\n");
    } else if (rows.length === 0) {
      process.stdout.write((a.holes.length === 0 ? "no ?TODO in " + a.file : "no ?TODO matches --hole " + a.holes.join(", "))
        + (passed === 0 ? "" : " (" + String(passed) + " in the files it imports)") + "\n");
    } else {
      if (diff !== null && diff !== "") {
        process.stdout.write("\n" + diff);
      }
      process.stdout.write("\n" + summary_show(rows, a, ws.checks) + "\n"
        + (passed === 0 ? "" : String(passed) + " ?TODO in the files it imports were left (--no-deps)\n")
        + (a.dry ? "dry run: nothing written\n" : written.length > 0 ? "wrote " + written.map(rel).join(", ") + "\n" : "nothing written\n")
        + stale.map((f) => rel(f) + " changed while its holes were being filled and was left as it is: its terms are above\n").join(""));
    }
    return rows.length > 0 && filled === rows.length ? 0 : rows.length === 0 && a.holes.length === 0 ? 0 : 1;
  } finally {
    ws.close();
  }
}

// what was written to a pipe is not all out when the write returns (a --json
// report with a long term is more than a pipe holds): the exit waits for it
main().then((code) => process.stdout.end(() => process.exit(code)), (e) => {
  if (e instanceof Misuse) {
    process.stderr.write("canonical-bend: " + e.why + "\n\n" + USAGE + "\n");
    process.exit(2);
  }
  if (typeof e === "string") {
    process.stderr.write(e + "\n");
    process.exit(2);
  }
  throw e;
});
