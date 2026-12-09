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
async function cli(name: string, args: string[], check: (dir: string, out: string, code: number | null) => string | null | Promise<string | null>,
  env: Record<string, string> = {}, prep: (dir: string) => void = () => {}, piped: boolean = false): Promise<void> {
  if (only.length > 0 && !only.includes(name)) {
    return;
  }
  const d = fs.mkdtempSync(path.join(os.tmpdir(), "canonical-bend-test-"));
  fs.cpSync(path.join(HERE, "cases"), d, { recursive: true });
  prep(d);
  const argv = ["bun", path.join(ROOT, "src", "main.ts"), ...args.map((x) => x.replace("DIR", d))];
  // (piped: through a pipe of the system's, which holds 64 kB; the exit code is then cat's)
  const proc = Bun.spawnSync(piped ? ["sh", "-c", "\"$@\" | cat", "sh", ...argv] : argv, {
    cwd: d, stdout: "pipe", stderr: "pipe",
    env: { ...process.env, ...Object.fromEntries(Object.entries(env).map(([k, v]) => [k, v.replace("DIR", d)])) },
  });
  const out = proc.stdout.toString();
  const why = await check(d, out, proc.exitCode);
  process.stdout.write((why === null ? "ok    " : "FAIL  ") + name + "\n");
  if (why !== null) {
    failed += 1;
    process.stdout.write("      " + why + "\n" + (out + proc.stderr.toString()).split("\n").map((l) => "      " + l).join("\n") + "\n");
  }
  fs.rmSync(d, { recursive: true, force: true });
}
const holes = (d: string, f: string): number => fs.readFileSync(path.join(d, f), "utf8").split("?TODO").length - 1;
await cli("cli_default", ["uses_dep.bend"], (d, out, code) =>
  code !== 0 ? "exit " + String(code)
    : holes(d, "uses_dep.bend") !== 0 || holes(d, "dep/lemmas.bend") !== 0 ? "a ?TODO is left"
    : !out.includes("2 of 2 holes filled") || !out.includes("wrote dep/lemmas.bend, uses_dep.bend") ? "the summary" : null);
await cli("cli_dry_run", ["uses_dep.bend", "--dry-run"], (d, out, code) =>
  code !== 0 ? "exit " + String(code)
    : holes(d, "uses_dep.bend") !== 1 || holes(d, "dep/lemmas.bend") !== 1 ? "a file was written"
    : !out.includes("--- uses_dep.bend\n+++ uses_dep.bend\n@@ -4,4 +4,") || !out.includes("-  ?TODO\n+  match n:") ? "the diff"
    : !out.includes("dry run: nothing written") ? "the summary" : null);
await cli("cli_no_deps", ["uses_dep.bend", "--no-deps"], (d, out, code) =>
  code !== 0 ? "exit " + String(code)
    : holes(d, "uses_dep.bend") !== 0 || holes(d, "dep/lemmas.bend") !== 1 ? "the wrong files were written"
    : !out.includes("1 of 1 hole filled") || !out.includes("1 ?TODO in the files it imports were left") ? "the summary" : null);
await cli("cli_out", ["uses_dep.bend", "--out", "DIR/filled.bend"], (d, out, code) =>
  code !== 0 ? "exit " + String(code)
    : holes(d, "uses_dep.bend") !== 1 || holes(d, "dep/lemmas.bend") !== 1 || holes(d, "filled.bend") !== 0 ? "the wrong files were written" : null);
await cli("cli_false", ["false_goal.bend", "--json"], (d, out, code) => {
  const h = JSON.parse(out).holes[0];
  return code !== 1 ? "exit " + String(code)
    : h.reason !== "false" || !String(h.message).includes("add_one(0n) would prove {1n == 0n : Nat}") ? "the reason: " + String(h.reason)
    : h.seconds > 2 ? "a search was run" : null;
});
// --refine, with the model's answers read from a file: for the first hole
// one that is no term, one bend2 refuses, then a match whose cases the
// search fills; for the second a match whose cases stay open, which
// --partial writes, and then no answer at all.
await cli("cli_refine", ["refine.bend", "--split-depth", "0", "--timeout", "2", "--refine", "--partial", "--json"], async (d, out, code) => {
  const hs = JSON.parse(out).holes;
  return code !== 1 ? "exit " + String(code)
    : hs[0].status !== "filled" || hs[0].how !== "refinement" || hs[0].asks !== 3 ? "the first hole: " + JSON.stringify(hs[0])
    : hs[1].status !== "not found" || hs[1].asks !== 1 || !String(hs[1].partial).startsWith("match a:") || !String(hs[1].refine).includes("no answer is left")
      ? "the second hole: " + JSON.stringify(hs[1])
    : holes(d, "refine.bend") !== 2 ? "the partial proof was not written"
    : await bend_check(path.join(d, "refine.bend"));
}, { CANONICAL_BEND_REPLIES: "DIR/refine.replies.json" });
// a report longer than a pipe holds (the model's term is long) comes out whole
await cli("cli_refine_long", ["refine.bend", "--hole", "add_zero", "--split-depth", "0", "--timeout", "2", "--refine", "--json", "--dry-run"], (d, out, code) => {
  let hs: Array<{ status: string; term: string }>;
  try {
    hs = JSON.parse(out).holes;
  } catch {
    return "the report is cut: " + String(out.length) + " characters";
  }
  return hs[0].status !== "filled" || hs[0].term.length < 100_000 ? "the hole: " + hs[0].status : null;
}, { CANONICAL_BEND_REPLIES: "DIR/long.replies.json" }, (d) => {
  fs.writeFileSync(path.join(d, "long.replies.json"),
    JSON.stringify(["```bend\nmatch x:\n  # " + "long ".repeat(20_000) + "\n  case 0n:\n    ?TODO\n  case 1n+p:\n    ?TODO\n```"]));
}, true);
// a file too long to give the model whole is given by the declarations
// next to the hole and the ones named around it
await cli("cli_refine_long_file", ["refine.bend", "--hole", "add_zero", "--split-depth", "0", "--timeout", "2", "--refine", "--json", "--dry-run", "--dump", "DIR/dump"], (d, out, code) => {
  const h = JSON.parse(out).holes[0];
  const ask = fs.readFileSync(path.join(d, "dump", "add_zero.refine1.ask.md"), "utf8");
  return code !== 0 || h.status !== "filled" ? "exit " + String(code) + ", the hole: " + String(h.status)
    : !ask.includes("The file is long (3") || !/# \.\.\. \(\d+ declarations not shown\)/.test(ask) ? "the file is not said to be cut"
    : ask.length > 150_000 ? "the question has " + String(ask.length) + " characters"
    : !ask.includes("def add(a: Nat, b: Nat)") || !ask.includes("def filler29()") ? "a declaration named around the hole, or next to it, is not shown" : null;
}, { CANONICAL_BEND_REPLIES: "DIR/long.replies.json" }, (d) => {
  const f = path.join(d, "refine.bend");
  const filler = Array.from({ length: 30 }, (_, i) => "def filler" + String(i) + "() -> Nat:\n  # " + "long ".repeat(2000) + "\n  0n\n\n").join("");
  fs.writeFileSync(f, fs.readFileSync(f, "utf8").replace("def add_zero(", filler + "def add_zero("));
  fs.writeFileSync(path.join(d, "long.replies.json"), JSON.stringify(["```bend\nmatch x:\n  case 0n:\n    ?TODO\n  case 1n+p:\n    ?TODO\n```"]));
});
// --refine-alone: no search, before the model or on the holes of its term,
// so a term with holes goes back and a whole one is kept
await cli("cli_refine_alone", ["refine.bend", "--hole", "add_zero", "--timeout", "2", "--refine-alone", "--json", "--dry-run"], (d, out, code) => {
  const h = JSON.parse(out).holes[0];
  return code !== 0 || h.status !== "filled" || h.how !== "refinement" ? "exit " + String(code) + ", the hole: " + String(h.status)
    : h.asks !== 2 ? "answers: " + String(h.asks)
    : h.searches !== 0 ? "searches: " + String(h.searches) : null;
}, { CANONICAL_BEND_REPLIES: "DIR/alone.replies.json" }, (d) => {
  fs.writeFileSync(path.join(d, "alone.replies.json"), JSON.stringify([
    "```bend\nmatch x:\n  case 0n:\n    ?TODO\n  case 1n+p:\n    ?TODO\n```",
    "```bend\nmatch x:\n  case 0n:\n    {==}\n  case 1n+p:\n    Equal.cong(Nat, Nat, y => 1n+y, add(p, 0n), p, add_zero(p))\n```",
  ]));
});
// world.bend: assumptions that take a token. The search is given them with
// the token applied and with no equality (trim.ts), a lambda's variable used
// twice is written +x, and two binders renamed at once keep two names
await cli("cli_world", ["world.bend", "--only-premises", "--premise", "Rel_one", "--premise", "Rel_tail", "--premise", "Rel_rec", "--premise", "mk",
  "--split-depth", "0", "--timeout", "5", "--json", "--dry-run"], (d, out, code) => {
  const hs = JSON.parse(out).holes as Array<{ def: string; status: string; steps: number; term: string | null }>;
  const h = (n: string) => hs.find((x) => x.def === n);
  const [t, w, n] = [h("rel_trans"), h("twice"), h("named")];
  return code !== 0 || hs.some((x) => x.status !== "filled") ? "exit " + String(code) + ": " + hs.map((x) => x.def + " " + x.status).join(", ")
    : t === undefined || !(t.term ?? "").startsWith("Rel_rec(w, A, ") ? "rel_trans: " + String(t?.term)
    : t.steps > 20000 ? "rel_trans took " + String(t.steps) + " steps"
    : w?.term !== "k(+x => f(x, x))" ? "twice: " + String(w?.term)
    : n?.term !== "mk(w, A, x1 => x11 => r(x1, x11))" ? "named: " + String(n?.term) : null;
});
// the same file with every def offered: the premises asked for are searched
// first, and --no-narrow leaves that search out
await cli("cli_narrow", ["world.bend", "--hole", "named", "--premise", "mk", "--split-depth", "0", "--timeout", "5", "--json", "--dry-run"], (d, out, code) => {
  const h = JSON.parse(out).holes[0];
  return code !== 0 || h.status !== "filled" ? "exit " + String(code) : h.steps > 100 ? "steps: " + String(h.steps) : null;
});
await cli("cli_no_narrow", ["world.bend", "--hole", "named", "--premise", "mk", "--no-narrow", "--split-depth", "0", "--timeout", "5", "--json", "--dry-run"], (d, out, code) => {
  const h = JSON.parse(out).holes[0];
  return code !== 0 || h.status !== "filled" ? "exit " + String(code) : h.steps <= 100 ? "steps: " + String(h.steps) : null;
});
// without --refine nothing is asked, and --partial alone is refused
await cli("cli_refine_off", ["refine.bend", "--partial"], (d, out, code) => code !== 2 ? "exit " + String(code) : null);
process.stdout.write(failed === 0 ? "all passed\n" : String(failed) + " failed\n");
process.exit(failed === 0 ? 0 : 1);
