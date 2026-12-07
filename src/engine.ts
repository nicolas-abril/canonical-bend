// Runs canonical-engine (engine/: Canonical itself, as a command) on one
// problem and hands each term it finds to `on_term`, as it is found.

import * as fs from "node:fs";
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

export async function engine_run(problem: IRDecl, o: EngineOptions, on_term: (t: IRSpine) => Promise<boolean>): Promise<EngineResult> {
  const proc = Bun.spawn([
    o.bin, "-",
    "--timeout", String(Math.max(0.05, o.timeout)),
    "--count", String(o.count),
    "--threads", String(o.threads),
    "--max-mem", String(o.max_mem),
    ...(o.ai ? ["--ai"] : []),
  ], { stdin: "pipe", stdout: "pipe", stderr: "ignore" });
  proc.stdin.write(JSON.stringify(problem));
  proc.stdin.end();

  const result: EngineResult = { done: "error", steps: 0, found: 0, error: "the engine ended without an answer" };
  const dec = new TextDecoder();
  let buf = "";
  let over = false;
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
      if (await on_term(msg.term)) {
        // the engine answers SIGTERM with its last line, for the steps
        over = true;
        result.done = "stopped";
        delete result.error;
        proc.kill("SIGTERM");
        setTimeout(() => proc.kill("SIGKILL"), 2000).unref();
      }
    } else if (msg.done !== undefined) {
      result.done = over ? "stopped" : msg.done;
      result.steps = msg.steps;
      delete result.error;
    } else if (msg.error !== undefined && !over) {
      result.error = msg.error;
    }
  };
  for await (const chunk of proc.stdout) {
    buf += dec.decode(chunk, { stream: true });
    for (let nl = buf.indexOf("\n"); nl >= 0; nl = buf.indexOf("\n")) {
      await line(buf.slice(0, nl));
      buf = buf.slice(nl + 1);
    }
  }
  await line(buf);
  await proc.exited;
  return result;
}
