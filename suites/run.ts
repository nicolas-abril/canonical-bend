// suites/run.ts SUITE.bend [--timeout S] [--only NAME]... [--json OUT] [--all-premises] [-- ARGS]
//
// Runs canonical-bend on every hole of a suite file, one def at a time, each
// in a fresh process, the other holes left open (a def with a hole is used by
// its type). A def's premises are read from the `# premises:` comment above
// it and given with --only-premises, as upstream's `canonical [a, b]` does;
// --all-premises lets the search use every def above the hole instead. ARGS
// go to canonical-bend as they are, after the ones a line `# args:` of the
// suite names (with --refine among them a problem is
// given the time the model's answers take).
import * as fs from "node:fs";
import * as path from "node:path";
import * as child from "node:child_process";

type Problem = { name: string; line: number; lean: string; premises: string[] };
type Result = Problem & { status: string; how: string | null; asks: number; seconds: number; wall: number; candidates: number; steps: number; term: string | null };

const argv = process.argv.slice(2);
const rest = argv.includes("--") ? argv.splice(argv.indexOf("--")).slice(1) : [];
let file = "";
let timeout = 30;
let json = "";
let all = false;
const only: string[] = [];
for (let i = 0; i < argv.length; i += 1) {
  const a = argv[i];
  if (a === "--timeout") {
    timeout = Number(argv[++i]);
  } else if (a === "--only") {
    only.push(argv[++i]);
  } else if (a === "--json") {
    json = argv[++i];
  } else if (a === "--all-premises") {
    all = true;
  } else if (file === "" && !a.startsWith("--")) {
    file = a;
  } else {
    console.error("usage: suites/run.ts SUITE.bend [--timeout S] [--only NAME]... [--json OUT] [--all-premises] [-- ARGS]");
    process.exit(2);
  }
}
if (file === "" || !(timeout > 0)) {
  console.error("usage: suites/run.ts SUITE.bend [--timeout S] [--only NAME]... [--json OUT] [--all-premises] [-- ARGS]");
  process.exit(2);
}

// the defs whose body is one hole, with the comments right above them
function problems(text: string): Problem[] {
  const lines = text.split("\n");
  const out: Problem[] = [];
  for (let i = 0; i + 1 < lines.length; i += 1) {
    const def = /^def ([\w.]+)\(/.exec(lines[i]);
    if (def === null || lines[i + 1].trim() !== "?TODO") {
      continue;
    }
    const p: Problem = { name: def[1], line: i + 1, lean: "", premises: [] };
    for (let j = i - 1; j >= 0 && lines[j].startsWith("#"); j -= 1) {
      const note = /^# (lean|premises):(.*)$/.exec(lines[j]);
      if (note !== null && note[1] === "lean") {
        p.lean = note[2].trim();
      } else if (note !== null) {
        p.premises = note[2].trim().split(/\s+/).filter((x) => x !== "");
      }
    }
    out.push(p);
  }
  return out;
}

const root = path.dirname(import.meta.dir);
// a suite may name the flags it is to be run with: a line `# args: ...`
const own = (/^# args:(.*)$/m.exec(fs.readFileSync(file, "utf8"))?.[1] ?? "").trim().split(/\s+/).filter((x) => x !== "");
const todo = problems(fs.readFileSync(file, "utf8")).filter((p) => only.length === 0 || only.includes(p.name));
const results: Result[] = [];
for (const p of todo) {
  const args = [path.join(root, "src/main.ts"), file, "--hole", p.name, "--timeout", String(timeout), "--json", "--dry-run"];
  if (!all) {
    args.push("--only-premises");
  }
  for (const x of p.premises) {
    args.push("--premise", x);
  }
  const t0 = Date.now();
  const run = child.spawnSync(process.execPath, args.concat(own, rest), { encoding: "utf8", timeout: (timeout * 2 + 30 + (rest.includes("--refine") ? 3600 : 0)) * 1000, maxBuffer: 1 << 26 });
  const wall = (Date.now() - t0) / 1000;
  let hole: Record<string, unknown> = { status: "crash" };
  try {
    const holes = JSON.parse(run.stdout).holes as Array<Record<string, unknown>>;
    hole = holes.length === 1 ? holes[0] : { status: "holes" };
  } catch {
    // the status stays "crash"
  }
  const r: Result = { ...p, status: String(hole.status), how: typeof hole.how === "string" ? hole.how : null, asks: Number(hole.asks ?? 0),
    seconds: Number(hole.seconds ?? wall), wall,
    candidates: Number(hole.candidates ?? 0), steps: Number(hole.steps ?? 0), term: typeof hole.term === "string" ? hole.term : null };
  results.push(r);
  console.log(r.name.padEnd(26) + r.status.padEnd(12) + r.seconds.toFixed(2).padStart(7) + "s   "
    + (r.asks === 0 ? "" : "model: " + String(r.asks) + (r.asks === 1 ? " answer   " : " answers   ")) + "lean: " + r.lean);
}

const filled = results.filter((r) => r.status === "filled");
const times = filled.map((r) => r.seconds).sort((a, b) => a - b);
const lean = results.filter((r) => r.lean.startsWith("canonical"));
console.log("");
const refined = filled.filter((r) => r.how === "refinement").length;
console.log(`${filled.length} of ${results.length} filled within ${timeout}s` + (refined === 0 ? "" : `, ${refined} of them from a model's partial proof`) + (times.length === 0 ? "" :
  ` (median ${times[times.length >> 1].toFixed(2)}s, slowest ${times[times.length - 1].toFixed(2)}s)`));
if (lean.length > 0) {
  console.log(`of the ${lean.length} the Lean file solves with canonical: ${lean.filter((r) => r.status === "filled").length}; ` +
    `of the ${results.length - lean.length} it leaves as sorry: ${filled.length - lean.filter((r) => r.status === "filled").length}`);
}
if (json !== "") {
  fs.writeFileSync(json, JSON.stringify({ file, timeout, results }, null, 1) + "\n");
}
process.exit(filled.length === results.length ? 0 : 1);
