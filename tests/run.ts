#!/usr/bin/env bun
// Runs canonical-bend on a copy of every file of tests/cases and compares
// the status of each hole, in report order, with the one expected here. A
// file whose holes were all filled must then have no ?TODO left and check,
// whole, with bend2. Then what the command writes: everything by default,
// nothing with --dry-run, the file alone with --no-deps and --out.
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
  ["forward", ["filled", "filled", "filled", "filled", "filled"], []],
  ["side", ["filled", "filled", "filled", "filled", "filled"], []],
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
  const proc = Bun.spawnSync(["bun", path.join(ROOT, "src", "main.ts"), file, "--json", "--timeout", "20", ...extra], {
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

// What is written. uses_dep has one hole and imports dep/lemmas, which has
// one; false_goal has a statement that is false at 0n.
function cli(name: string, args: string[], check: (dir: string, out: string, code: number | null) => string | null): void {
  if (only.length > 0 && !only.includes(name)) {
    return;
  }
  const d = fs.mkdtempSync(path.join(os.tmpdir(), "canonical-bend-test-"));
  fs.cpSync(path.join(HERE, "cases"), d, { recursive: true });
  const proc = Bun.spawnSync(["bun", path.join(ROOT, "src", "main.ts"), ...args.map((x) => x.replace("DIR", d))], { cwd: d, stdout: "pipe", stderr: "pipe" });
  const out = proc.stdout.toString();
  const why = check(d, out, proc.exitCode);
  process.stdout.write((why === null ? "ok    " : "FAIL  ") + name + "\n");
  if (why !== null) {
    failed += 1;
    process.stdout.write("      " + why + "\n" + (out + proc.stderr.toString()).split("\n").map((l) => "      " + l).join("\n") + "\n");
  }
  fs.rmSync(d, { recursive: true, force: true });
}
const holes = (d: string, f: string): number => fs.readFileSync(path.join(d, f), "utf8").split("?TODO").length - 1;
cli("cli_default", ["uses_dep.bend"], (d, out, code) =>
  code !== 0 ? "exit " + String(code)
    : holes(d, "uses_dep.bend") !== 0 || holes(d, "dep/lemmas.bend") !== 0 ? "a ?TODO is left"
    : !out.includes("2 of 2 holes filled") || !out.includes("wrote dep/lemmas.bend, uses_dep.bend") ? "the summary" : null);
cli("cli_dry_run", ["uses_dep.bend", "--dry-run"], (d, out, code) =>
  code !== 0 ? "exit " + String(code)
    : holes(d, "uses_dep.bend") !== 1 || holes(d, "dep/lemmas.bend") !== 1 ? "a file was written"
    : !out.includes("--- uses_dep.bend\n+++ uses_dep.bend\n@@ -4,4 +4,") || !out.includes("-  ?TODO\n+  match n:") ? "the diff"
    : !out.includes("dry run: nothing written") ? "the summary" : null);
cli("cli_no_deps", ["uses_dep.bend", "--no-deps"], (d, out, code) =>
  code !== 0 ? "exit " + String(code)
    : holes(d, "uses_dep.bend") !== 0 || holes(d, "dep/lemmas.bend") !== 1 ? "the wrong files were written"
    : !out.includes("1 of 1 hole filled") || !out.includes("1 ?TODO in the files it imports were left") ? "the summary" : null);
cli("cli_out", ["uses_dep.bend", "--out", "DIR/filled.bend"], (d, out, code) =>
  code !== 0 ? "exit " + String(code)
    : holes(d, "uses_dep.bend") !== 1 || holes(d, "dep/lemmas.bend") !== 1 || holes(d, "filled.bend") !== 0 ? "the wrong files were written" : null);
cli("cli_false", ["false_goal.bend", "--json"], (d, out, code) => {
  const h = JSON.parse(out).holes[0];
  return code !== 1 ? "exit " + String(code)
    : h.reason !== "false" || !String(h.message).includes("add_one(0n) would prove {1n == 0n : Nat}") ? "the reason: " + String(h.reason)
    : h.seconds > 2 ? "a search was run" : null;
});
process.stdout.write(failed === 0 ? "all passed\n" : String(failed) + " failed\n");
process.exit(failed === 0 ? 0 : 1);
