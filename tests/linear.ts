#!/usr/bin/env bun
// Checks the engine's counting of uses against bend2's, on the holes of
// tests/linear: each has variables of every quantity in reach and an example
// no term satisfies, so the search keeps going and bend2 judges every term.
//
// Each hole is searched twice. Without counting (--no-linear), bend2 refuses
// some terms for their uses and the rest for the example. With counting, and
// more terms asked for, two things must hold:
//
//   - bend2 refuses no term for its uses (the engine counts what bend2 does);
//     a lambda's variable of data used twice aside, which is written again
//     with `+x`;
//   - every term bend2 did not refuse for its uses in the first run is found
//     again (the engine prunes nothing bend2 would take).
//
// The learned heuristic is off (--no-ai), and so is the search with the
// goal's own premises (--no-narrow): the first changes the order terms come
// in, the second gives as many as its share of the time allows, and the
// second run is held to the first one's terms. A term the second run has not
// come to is looked for in a third, longer one.
//
//   bun tests/linear.ts [NAME...]

import * as fs from "node:fs";
import * as path from "node:path";
import * as url from "node:url";

const HERE = path.dirname(url.fileURLToPath(import.meta.url));
const ROOT = path.resolve(HERE, "..");
const DIR = path.join(HERE, "linear");

// a term found, and what bend2 said: null when it took it
type Verdict = { term: string; refusal: string | null };

// bend2's two complaints about uses: a variable consumed twice, and an
// erased variable (-x expected) used where uses count
function about_uses(refusal: string | null): boolean {
  return refusal !== null && (refusal.includes("consumed more than once") || /^expected : -(\S+); observed : \1$/.test(refusal.trim()));
}

function run(file: string, count: number, timeout: number, extra: string[]): Verdict[] {
  const proc = Bun.spawnSync(["bun", path.join(ROOT, "src", "main.ts"), file, "--dry-run", "--hole", "f", "--split-depth", "0", "--verbose",
    "--count", String(count), "--timeout", String(timeout), "--premise", "pick", "--premise", "both", "--premise", "Nat.add", "--no-ai", "--no-narrow", ...extra], {
    cwd: ROOT, stdout: "pipe", stderr: "pipe",
  });
  const out: Verdict[] = [];
  for (const line of proc.stderr.toString().split("\n")) {
    const c = /^\s+candidate: (.*)$/.exec(line);
    const r = /^\s+refused: (.*)$/.exec(line);
    if (c !== null) {
      out.push({ term: c[1], refusal: null });
    } else if (r !== null && out.length > 0) {
      out[out.length - 1].refusal = r[1];
    }
  }
  return out;
}

const only = process.argv.slice(2);
let failed = 0;
for (const f of fs.readdirSync(DIR).filter((f) => f.endsWith(".bend")).sort()) {
  const name = f.slice(0, -5);
  if (only.length > 0 && !only.includes(name)) {
    continue;
  }
  const file = path.join(DIR, f);
  const free = run(file, 100, 6, ["--no-linear"]);
  const counted = run(file, 1000, 20, []);
  const found = new Set(counted.map((v) => v.term));
  // (a lambda's variable used twice is first written plain, and bend2 asks
  // for `+x`: that refusal is not a leak when the marked term comes next
  // and is not refused for its uses)
  const marked = (v: Verdict, next: Verdict | undefined): boolean =>
    next !== undefined && next.term.replace(/\+(\w+ =>)/g, "$1") === v.term && next.term !== v.term && !about_uses(next.refusal);
  const leaked = (vs: Verdict[]): Verdict[] => vs.filter((v, i) => about_uses(v.refusal) && !marked(v, vs[i + 1]));
  const leaks = leaked(counted);
  // (the first three quarters of the first run: its last terms are of a
  // size the second run, cut at its count, has not seen all the terms of,
  // and which of them come first is not the same from run to run)
  let lost = free.slice(0, Math.floor(free.length * 3 / 4)).filter((v) => !about_uses(v.refusal) && !found.has(v.term));
  // (the search comes to terms in an order of their cost that counting
  // changes: variables that may be used once keep the parts of a term
  // that could use them in one search, where they would be searched apart.
  // A term the second run has not come to is looked for further on.)
  if (lost.length > 0) {
    const further = run(file, 30000, 90, []);
    further.forEach((v) => found.add(v.term));
    leaks.push(...leaked(further));
    lost = lost.filter((v) => !found.has(v.term));
  }
  const cut = free.filter((v) => about_uses(v.refusal)).length;
  const ok = leaks.length === 0 && lost.length === 0 && free.length > 0 && cut > 0;
  process.stdout.write((ok ? "ok    " : "FAIL  ") + name.padEnd(20) + " without counting " + String(cut) + " of " + String(free.length)
    + " terms refused for their uses; with it " + String(leaks.length) + " of " + String(counted.length) + ", " + String(lost.length) + " lost\n");
  if (!ok) {
    failed += 1;
    for (const v of leaks.slice(0, 5)) {
      process.stdout.write("      bend2 refuses for its uses: " + v.term + " (" + String(v.refusal) + ")\n");
    }
    for (const v of lost.slice(0, 5)) {
      process.stdout.write("      not found with counting: " + v.term + "\n");
    }
  }
}
process.stdout.write(failed === 0 ? "all passed\n" : String(failed) + " failed\n");
process.exit(failed === 0 ? 0 : 1);
