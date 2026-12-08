// Runs canonical-engine (engine/: Canonical itself, as a command) on one
// problem and hands each term it finds to `on_term`, as it is found.

import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { ROOT } from "./bend.ts";
import type { IRDecl, IRSpine } from "./ir.ts";

export type EngineOptions = {
  bin: string;
  timeout: number;   // seconds
  count: number;     // terms to ask for
  threads: number;
  max_mem: number;   // MB
  ai: boolean;
};

// How a run ended: "stopped" (on_term asked to), "count", "exhausted" (no
// more terms exist), "timeout", "memory", or "error".
export type EngineResult = { done: string; steps: number; found: number; error?: string };

export function engine_path(given?: string): string {
  const bin = given ?? process.env.CANONICAL_ENGINE ?? path.join(ROOT, "engine", "target", "release", "canonical-engine");
  if (!fs.existsSync(bin)) {
    throw "canonical-bend: no engine at " + bin + "\n"
      + "Build it: cargo build --release --manifest-path engine/Cargo.toml (or point --engine or $CANONICAL_ENGINE at a canonical-engine binary).";
  }
  return bin;
}

// `ctl.stop`, set here, ends the run from outside (it then ends "stopped").
export type EngineCtl = { stop: (() => void) | null };

export async function engine_run(problem: IRDecl, o: EngineOptions, on_term: (t: IRSpine) => Promise<boolean>, ctl?: EngineCtl): Promise<EngineResult> {
  // the problem goes by file: a pipe to a process that may end early (it
  // refuses its arguments, it is out of memory) breaks under the writer
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "canonical-problem-"));
  const file = path.join(dir, "problem.json");
  fs.writeFileSync(file, JSON.stringify(problem));
  const proc = Bun.spawn([
    o.bin, file,
    "--timeout", String(Math.max(0.05, o.timeout)),
    "--count", String(o.count),
    "--threads", String(o.threads),
    "--max-mem", String(o.max_mem),
    ...(o.ai ? ["--ai"] : []),
  ], { stdin: "ignore", stdout: "pipe", stderr: "ignore" });

  const result: EngineResult = { done: "error", steps: 0, found: 0, error: "the engine ended without an answer" };
  // the engine ends by itself a second past its time; should it not, it is
  // ended here (the time on_term takes, bend2's checks, is not the engine's)
  let waiting = 0;
  let late = false;
  const watch = setInterval(() => {
    waiting = busy ? 0 : waiting + 0.25;
    if (waiting > Math.max(0.05, o.timeout) + 3 && proc.exitCode === null) {
      late = true;
      proc.kill("SIGKILL");
    }
  }, 250);
  let busy = false;
  const dec = new TextDecoder();
  let buf = "";
  let over = false;
  const stop = (): void => {
    // the engine answers SIGTERM with its last line, for the steps
    if (!over) {
      over = true;
      result.done = "stopped";
      delete result.error;
      if (proc.exitCode === null) {
        proc.kill("SIGTERM");
        setTimeout(() => proc.kill("SIGKILL"), 2000).unref();
      }
    }
  };
  if (ctl !== undefined) {
    ctl.stop = stop;
  }
  const line = async (text: string): Promise<void> => {
    if (text.trim() === "") {
      return;
    }
    const msg = JSON.parse(text);
    if (msg.term !== undefined) {
      if (over) {
        return;
      }
      result.found += 1;
      busy = true;
      let enough: boolean;
      try {
        enough = await on_term(msg.term);
      } finally {
        busy = false;
      }
      if (enough) {
        stop();
      }
    } else if (msg.done !== undefined) {
      result.done = over ? "stopped" : msg.done;
      result.steps = msg.steps;
      delete result.error;
    } else if (msg.error !== undefined && !over) {
      result.error = msg.error;
    }
  };
  try {
    for await (const chunk of proc.stdout) {
      buf += dec.decode(chunk, { stream: true });
      for (let nl = buf.indexOf("\n"); nl >= 0; nl = buf.indexOf("\n")) {
        await line(buf.slice(0, nl));
        buf = buf.slice(nl + 1);
      }
    }
    await line(buf);
  } finally {
    // on_term threw (the hole's time is up): the engine does not outlive it
    if (proc.exitCode === null && !over) {
      proc.kill("SIGKILL");
    }
    clearInterval(watch);
    fs.rmSync(dir, { recursive: true, force: true });
  }
  if (late && result.done === "error") {
    result.done = "timeout";
    delete result.error;
  }
  await proc.exited;
  return result;
}
