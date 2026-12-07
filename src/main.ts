#!/usr/bin/env bun
// canonical-bend: fills the ?TODO holes of a Bend 2 file with terms found by
// Canonical and accepted by bend2's checker.

import * as fs from "node:fs";
import * as path from "node:path";

import { bend_load } from "./bend.ts";
import { engine_path } from "./engine.ts";
import { TODO, hole_def, holes_scan, line_col } from "./holes.ts";
import { Solver, type Report, type SolveOptions } from "./solve.ts";
import { Workspace } from "./workspace.ts";

const USAGE = `usage: canonical-bend FILE.bend [options]

Fills each ?TODO of FILE.bend, and of the local files it imports, with a term
found by Canonical and accepted by bend2. Prints a report; the files are only
written with --in-place or --out.

  --hole NAME        only the holes of the def NAME, or the hole at line NAME
                     (or LINE:COL); may be repeated
  --timeout SECONDS  time for each hole (default 30)
  --count N          candidates checked by bend2 per search (default 16)
  --premise NAME     a def the search may also use; may be repeated
  --only-premises    use only the defs the goal names and the --premise ones
  --no-pairs         no case splits on two variables at once
  --split-depth N    nested case splits (default 2; 0 for none)
  --no-linear        do not have Canonical count uses: it then proposes terms
                     that use a variable more often than bend2 allows, and
                     bend2 refuses them one by one
  --no-simp          no rewriting of an equation's sides with the equations
                     at hand (premises, hypotheses, induction hypotheses)
  --in-place         write the filled holes back to the files
  --out PATH         write FILE.bend with its filled holes to PATH
  --json             the report as JSON
  --verbose          the searches, on stderr
  --dump DIR         write every problem given to Canonical to DIR, as JSON
  --bend2 DIR        the bend2/ directory of a bendlang/bend checkout
                     (default $BEND2_DIR, then vendor/bend2)
  --engine PATH      the canonical-engine binary
                     (default $CANONICAL_ENGINE, then engine/target/release)
  --threads N        Canonical's threads (default 4)
  --max-mem MB       Canonical's memory, per search (default 2048)
  --ai               Canonical's learned heuristic (needs a GPU; slow to start)

Exits 0 when every hole asked for is filled, 1 when one is not, 2 on misuse.`;

type Args = {
  file: string;
  holes: string[];
  in_place: boolean;
  out: string | null;
  json: boolean;
  bend2: string | undefined;
  engine: string | undefined;
  solve: Omit<SolveOptions, "engine"> & { threads: number; max_mem: number; ai: boolean };
};

class Misuse {
  constructor(readonly why: string) {}
}

function args_parse(argv: string[]): Args {
  const a: Args = {
    file: "", holes: [], in_place: false, out: null, json: false, bend2: undefined, engine: undefined,
    solve: {
      premises: [], only_premises: false, linear: true, simp: true, timeout: 30, count: 16, pairs: true, split_depth: 2,
      verbose: false, dump: null, threads: 4, max_mem: 2048, ai: false,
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
      case "--split-depth": a.solve.split_depth = number(0, true); break;
      case "--no-linear": a.solve.linear = false; break;
      case "--no-simp": a.solve.simp = false; break;
      case "--in-place": a.in_place = true; break;
      case "--out": a.out = value(); break;
      case "--json": a.json = true; break;
      case "--verbose": a.solve.verbose = true; break;
      case "--dump": a.solve.dump = value(); break;
      case "--bend2": a.bend2 = value(); break;
      case "--engine": a.engine = value(); break;
      case "--threads": a.solve.threads = number(1, true); break;
      case "--max-mem": a.solve.max_mem = number(64, true); break;
      case "--ai": a.solve.ai = true; break;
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
  if (a.in_place && a.out !== null) {
    throw new Misuse("--in-place and --out are exclusive");
  }
  a.file = files[0];
  if (!fs.existsSync(a.file) || !fs.statSync(a.file).isFile()) {
    throw new Misuse(a.file + " is not a file");
  }
  return a;
}

type Row = Report & { file: string; line: number; col: number; def: string | null };

function wanted(holes: string[], def: string | null, line: number, col: number): boolean {
  return holes.length === 0 || holes.some((h) => h === def || h === String(line) || h === String(line) + ":" + String(col));
}

function row_show(r: Row): string {
  const s = (n: number, one: string): string => String(n) + " " + one + (n === 1 ? "" : (one.endsWith("ch") ? "es" : "s"));
  let out = r.file + ":" + String(r.line) + ":" + String(r.col) + (r.def === null ? "" : " in " + r.def) + ": "
    + r.status.toUpperCase() + " (" + r.seconds.toFixed(2) + "s, " + s(r.searches, "search") + ", "
    + s(r.candidates, "candidate") + ", " + s(r.steps, "step") + ")";
  // a term's later lines are indented for the hole's column
  const pad = " ".repeat(r.col - 1);
  const term = r.term === null ? null : r.term.split("\n").map((l, i) => i > 0 && l.startsWith(pad) ? l.slice(pad.length) : l).join("\n");
  for (const text of [term, r.message]) {
    if (text !== null) {
      out += "\n" + text.split("\n").map((l) => "  " + l).join("\n");
    }
  }
  return out;
}

async function main(): Promise<number> {
  const a = args_parse(process.argv.slice(2));
  await bend_load(a.bend2);
  const { threads, max_mem, ai, ...rest } = a.solve;
  const o: SolveOptions = { ...rest, engine: { bin: engine_path(a.engine), threads, max_mem, ai } };

  const ws = await Workspace.open(a.file);
  const rows: Row[] = [];
  const changed: string[] = [];
  const entry = ws.files[ws.files.length - 1];
  try {
    const rel = (file: string): string => {
      const r = path.relative(process.cwd(), file);
      return r === "" || r.startsWith("..") ? file : r;
    };
    for (const file of ws.files) {
      // holes are reported, and asked for, where they are in the file as it
      // was given: a fill has no ?TODO, so the nth hole stays the nth
      const given = ws.get(file);
      const places = holes_scan(given).map((off) => ({ at: line_col(given, off), def: hole_def(given, off) }));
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
        const row: Row = { file: rel(file), line, col, def, ...report };
        rows.push(row);
        if (!a.json) {
          process.stdout.write(row_show(row) + "\n");
        }
        if (report.term !== null) {
          ws.set(file, text.slice(0, off) + report.term + text.slice(off + TODO.length));
          if (!changed.includes(file)) {
            changed.push(file);
          }
        } else {
          left += 1;
        }
      }
    }
    if (a.in_place) {
      for (const file of changed) {
        fs.writeFileSync(file, ws.get(file));
      }
    } else if (a.out !== null) {
      fs.writeFileSync(a.out, ws.get(entry));
    }
    const filled = rows.filter((r) => r.status === "filled").length;
    if (a.json) {
      process.stdout.write(JSON.stringify({ holes: rows, filled, checks: ws.checks }, null, 2) + "\n");
    } else if (rows.length === 0) {
      process.stdout.write(a.holes.length === 0 ? "no ?TODO in " + a.file + "\n" : "no ?TODO matches --hole " + a.holes.join(", ") + "\n");
    } else {
      process.stdout.write(String(filled) + " of " + String(rows.length) + " filled (" + String(ws.checks) + " bend2 checks)"
        + (a.in_place && changed.length > 0 ? ", written to " + changed.map(rel).join(", ")
          : a.out !== null ? ", written to " + a.out : "") + "\n");
    }
    return rows.length > 0 && filled === rows.length ? 0 : rows.length === 0 && a.holes.length === 0 ? 0 : 1;
  } finally {
    ws.close();
  }
}

main().then((code) => process.exit(code), (e) => {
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
