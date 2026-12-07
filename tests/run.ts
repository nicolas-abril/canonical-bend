#!/usr/bin/env bun
// Runs canonical-bend --in-place on a copy of every file of tests/cases and
// compares the status of each hole, in report order, with the one expected
// here. A file whose holes were all filled must then have no ?TODO left and
// check, whole, with bend2.
//
//   bun tests/run.ts [NAME...]

import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import * as url from "node:url";

const HERE = path.dirname(url.fileURLToPath(import.meta.url));
const ROOT = path.resolve(HERE, "..");
const BEND = process.env.BEND2_DIR ?? path.join(ROOT, "vendor", "bend2");

// name, the statuses expected, extra arguments, and where it matters the
// most candidates bend2 may be asked to check: with uses counted by the
// engine, terms that use a linear variable twice never get that far
const CASES: Array<[string, string[], string[], number?]> = [
  ["nat_add_zero", ["filled"], []],
  ["nat_add_succ", ["filled"], []],
  ["list_append_nil", ["filled"], []],
  ["list_length_append", ["filled"], []],
  ["inside_body", ["filled", "filled"], []],
  ["law_hole", ["filled"], []],
  ["program_spec", ["filled"], []],
  ["user_type", ["filled", "filled"], ["--premise", "Nat.add"]],
  ["uses_dep", ["filled", "filled"], [], 6],
  ["dead_hole", ["filled"], ["--premise", "Nat.add"]],
  ["many_uses", ["filled"], []],
  ["pair_split", ["filled"], ["--split-depth", "1"]],
  ["absurd", ["filled"], []],
  ["false_goal", ["not found"], ["--timeout", "3"]],
  ["literals", ["filled", "filled", "filled", "filled", "filled", "filled"], []],
  ["template", ["filled", "filled"], []],
  ["opaque", ["filled", "filled", "filled"], []],
  ["word_goal", ["not found"], ["--timeout", "3"]],
  ["rewrite", ["filled", "filled", "filled", "filled", "filled"], [], 8],
];

const B = await import(path.join(BEND, "bend.ts"));

async function bend_check(file: string): Promise<string | null> {
  const book = B.book_nil();
  try {
    await B.book_load(book, B.BASE_BEND, "", new Map());
    await B.book_load(book, file, "", new Map([[B.BASE_BEND, ""]]));
    B.book_valid(book);
    return null;
  } catch (e) {
    return typeof e === "object" && e !== null && (e as { $?: string }).$ === "Err" ? B.err_show(e) : String(e);
  }
}

const only = process.argv.slice(2);
const dir = fs.mkdtempSync(path.join(os.tmpdir(), "canonical-bend-test-"));
fs.cpSync(path.join(HERE, "cases"), dir, { recursive: true });
let failed = 0;
for (const [name, want, extra, most] of CASES) {
  if (only.length > 0 && !only.includes(name)) {
    continue;
  }
  const file = path.join(dir, name + ".bend");
  const start = performance.now();
  const proc = Bun.spawnSync(["bun", path.join(ROOT, "src", "main.ts"), file, "--json", "--in-place", "--timeout", "20", ...extra], {
    cwd: ROOT, stdout: "pipe", stderr: "pipe",
  });
  const secs = ((performance.now() - start) / 1000).toFixed(1);
  let got: string[] = [];
  let why = "";
  let candidates = 0;
  try {
    const report = JSON.parse(proc.stdout.toString());
    got = report.holes.map((h: { status: string }) => h.status);
    candidates = report.holes.reduce((n: number, h: { candidates: number }) => n + h.candidates, 0);
    why = report.holes.filter((h: { status: string }) => h.status !== "filled")
      .map((h: { message: string | null }) => h.message ?? "").join("\n");
  } catch {
    why = proc.stdout.toString() + proc.stderr.toString();
  }
  const all = want.every((s) => s === "filled");
  let ok = got.join(",") === want.join(",") && proc.exitCode === (all ? 0 : 1);
  if (ok && most !== undefined && candidates > most) {
    ok = false;
    why = String(candidates) + " candidates were checked, more than the " + String(most) + " expected";
  }
  if (ok && all) {
    const text = fs.readFileSync(file, "utf8");
    const fail = text.includes("?TODO") ? "a ?TODO is left in the file" : await bend_check(file);
    if (fail !== null) {
      ok = false;
      why = "the filled file does not check:\n" + fail + "\n" + text;
    }
  }
  process.stdout.write((ok ? "ok    " : "FAIL  ") + name.padEnd(20) + " " + got.join(",") + " (" + secs + "s)\n");
  if (!ok) {
    failed += 1;
    process.stdout.write("      expected " + want.join(",") + "; exit " + String(proc.exitCode) + "\n"
      + why.split("\n").map((l) => "      " + l).join("\n") + "\n");
  }
}
fs.rmSync(dir, { recursive: true, force: true });
process.stdout.write(failed === 0 ? "all passed\n" : String(failed) + " failed\n");
process.exit(failed === 0 ? 0 : 1);
