// The language model --refine asks for partial proofs (refine.ts has the
// words, solve.ts the loop). A conversation is opened per hole: the hole and
// its file first, then what bend2 and the search made of each answer.
//
// Two ways to reach Claude:
//
//   api      the Anthropic SDK, with the credentials it finds itself
//            ($ANTHROPIC_API_KEY, $ANTHROPIC_AUTH_TOKEN, an `ant auth login`
//            profile)
//   claude   the `claude` command of Claude Code in print mode, with the
//            login it has: for a machine with Claude Code and no API key
//
// Whatever is said goes to Anthropic: the file, the files it imports, the
// goals. Nothing is sent unless --refine is given.

import * as fs from "node:fs";
import * as os from "node:os";

export const MODEL = "claude-opus-5-5";

// the model could not be asked (no credentials, no network, a refusal): the
// hole is left as the search left it, and no other hole asks again
export class ModelError {
  constructor(readonly why: string) {}
}

export type Chat = {
  // the model's answer to `text`, said after everything said before
  say(text: string): Promise<string>;
};

export type Model = {
  name: string;
  open(system: string): Chat;
};

export type Via = "auto" | "api" | "claude";

// The models that take the server-side fallback: a request one of them
// declines (a classifier's false positive on an unfamiliar language, say) is
// answered by the model Anthropic names for it, in the same call.
const FALLBACK = new Set(["claude-fable-5-2", "claude-fable-5-1", "claude-opus-5-5", "claude-opus-5", "claude-sonnet-5-5"]);

function model_api(id: string, log: (msg: string) => void): Model {
  return {
    name: id + " (Anthropic API)",
    open(system: string): Chat {
      // the SDK is loaded when first asked: a run with no --refine, or one
      // through the claude command, needs none of it
      type SDK = typeof import("@anthropic-ai/sdk");
      type Message = import("@anthropic-ai/sdk").default.Beta.BetaMessageParam;
      let sdk: SDK | null = null;
      let client: InstanceType<SDK["default"]> | null = null;
      const messages: Message[] = [];
      return {
        async say(text: string): Promise<string> {
          if (sdk === null) {
            try {
              sdk = await import("@anthropic-ai/sdk");
            } catch {
              throw new ModelError("the Anthropic SDK is not installed: run `bun install` in canonical-bend's directory");
            }
          }
          const Anthropic = sdk.default;
          messages.push({ role: "user", content: text });
          try {
            client ??= new Anthropic();
            // streamed: at high effort an answer can take minutes of thinking
            const stream = client.beta.messages.stream({
              model: id,
              max_tokens: 64000,
              output_config: { effort: "high" },
              // the system prompt and the file are the same from answer to
              // answer, and from hole to hole of a file
              cache_control: { type: "ephemeral" },
              system,
              messages,
              ...(FALLBACK.has(id) ? { betas: ["server-side-fallback-2026-07-01"], fallbacks: "default" as const } : {}),
            });
            const msg = await stream.finalMessage();
            log("    " + msg.model + ": " + String(msg.usage.input_tokens + (msg.usage.cache_read_input_tokens ?? 0) + (msg.usage.cache_creation_input_tokens ?? 0))
              + " tokens in (" + String(msg.usage.cache_read_input_tokens ?? 0) + " cached), " + String(msg.usage.output_tokens) + " out");
            if (msg.stop_reason === "refusal") {
              throw new ModelError("the model declined the request" + (msg.stop_details?.category ? " (" + msg.stop_details.category + ")" : ""));
            }
            if (msg.stop_reason === "max_tokens") {
              throw new ModelError("the model's answer was cut at its length limit");
            }
            // whole, thinking blocks and all: the next request reads them
            messages.push({ role: "assistant", content: msg.content });
            return msg.content.map((b) => b.type === "text" ? b.text : "").join("");
          } catch (e) {
            if (e instanceof ModelError) {
              throw e;
            }
            if (e instanceof Anthropic.AuthenticationError) {
              throw new ModelError("the Anthropic API refuses the credentials: run `ant auth login`, or set ANTHROPIC_API_KEY");
            }
            if (e instanceof Anthropic.PermissionDeniedError || e instanceof Anthropic.NotFoundError) {
              throw new ModelError("the Anthropic API does not serve " + id + " to these credentials: " + e.message);
            }
            if (e instanceof Anthropic.RateLimitError) {
              throw new ModelError("the Anthropic API's rate limit was reached: " + e.message);
            }
            if (e instanceof Anthropic.APIConnectionError) {
              throw new ModelError("the Anthropic API could not be reached: " + e.message);
            }
            if (e instanceof Anthropic.APIError) {
              throw new ModelError("the Anthropic API answered " + String(e.status) + ": " + e.message);
            }
            if (e instanceof Anthropic.AnthropicError) {
              // (no credentials at all is raised here, before any request)
              throw new ModelError("the Anthropic SDK did not send the request: " + e.message.replace(/\.$/, "")
                + ". For credentials, run `ant auth login` or set ANTHROPIC_API_KEY; --refine-via claude uses Claude Code's login instead");
            }
            throw e;
          }
        },
      };
    },
  };
}

// The claude command keeps no conversation here (nothing of the run is left
// in Claude Code's sessions): what was said before is given again with each
// question.
function model_claude(id: string, log: (msg: string) => void): Model {
  return {
    name: id + " (claude command)",
    open(system: string): Chat {
      const turns: Array<[string, string]> = [];
      return {
        async say(text: string): Promise<string> {
          const prompt = turns.length === 0 ? text
            : turns.map(([q, a], i) => "<message " + String(i + 1) + ">\n" + q + "\n</message " + String(i + 1) + ">\n<your answer " + String(i + 1) + ">\n" + a + "\n</your answer " + String(i + 1) + ">\n").join("\n")
              + "\n<message " + String(turns.length + 1) + ">\n" + text + "\n</message " + String(turns.length + 1) + ">\n\nAnswer message " + String(turns.length + 1) + ".";
          let proc: Bun.Subprocess<"pipe", "pipe", "pipe">;
          try {
            proc = Bun.spawn(["claude", "-p", "--model", id, "--effort", "high", "--system-prompt", system, "--tools", "",
              "--strict-mcp-config", "--disable-slash-commands", "--no-session-persistence", "--output-format", "json"], {
              // away from the project: its CLAUDE.md is not the model's business
              cwd: fs.realpathSync(os.tmpdir()), stdin: "pipe", stdout: "pipe", stderr: "pipe",
            });
          } catch {
            throw new ModelError("the claude command is not on the PATH");
          }
          proc.stdin.write(prompt);
          await proc.stdin.end();
          // an answer takes a minute or two; one that takes a quarter of an
          // hour is not coming
          let late = false;
          const clock = setTimeout(() => {
            late = true;
            proc.kill();
          }, 15 * 60_000);
          const [out, err, code] = await Promise.all([new Response(proc.stdout).text(), new Response(proc.stderr).text(), proc.exited]);
          clearTimeout(clock);
          if (late) {
            throw new ModelError("the claude command gave no answer in 15 minutes");
          }
          let r: { result?: unknown; is_error?: unknown; total_cost_usd?: number; usage?: { input_tokens?: number; cache_read_input_tokens?: number; cache_creation_input_tokens?: number; output_tokens?: number } };
          try {
            r = JSON.parse(out);
          } catch {
            throw new ModelError("the claude command failed (exit " + String(code) + "): " + (err.trim() || out.trim()).slice(0, 400));
          }
          if (r.is_error === true || typeof r.result !== "string") {
            throw new ModelError("the claude command answered with an error: " + String(r.result ?? err.trim()).slice(0, 400));
          }
          const u = r.usage ?? {};
          log("    " + id + ": " + String((u.input_tokens ?? 0) + (u.cache_read_input_tokens ?? 0) + (u.cache_creation_input_tokens ?? 0))
            + " tokens in (" + String(u.cache_read_input_tokens ?? 0) + " cached), " + String(u.output_tokens ?? 0) + " out"
            + (typeof r.total_cost_usd === "number" ? ", $" + r.total_cost_usd.toFixed(4) : ""));
          turns.push([text, r.result]);
          return r.result;
        },
      };
    },
  };
}

// Answers written beforehand, one per question, for the tests: a JSON array
// of strings in the file $CANONICAL_BEND_REPLIES names.
function model_script(file: string): Model {
  const replies: string[] = JSON.parse(fs.readFileSync(file, "utf8"));
  return {
    name: "answers of " + file,
    open(): Chat {
      return {
        async say(): Promise<string> {
          const r = replies.shift();
          if (r === undefined) {
            throw new ModelError("no answer is left in " + file);
          }
          return r;
        },
      };
    },
  };
}

export function model_open(via: Via, id: string, log: (msg: string) => void): Model {
  const script = process.env.CANONICAL_BEND_REPLIES;
  if (script !== undefined && script !== "") {
    return model_script(script);
  }
  if (via === "api" || (via === "auto" && (process.env.ANTHROPIC_API_KEY || process.env.ANTHROPIC_AUTH_TOKEN))) {
    return model_api(id, log);
  }
  if (via === "claude" || Bun.which("claude") !== null) {
    return model_claude(id, log);
  }
  // no key in the environment and no claude command: the SDK may still find
  // a profile of `ant auth login`, and says what to do if it does not
  return model_api(id, log);
}
