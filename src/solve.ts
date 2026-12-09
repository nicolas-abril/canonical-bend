// Filling one hole.
//
// A hole is first given to Canonical as it stands. A hole that is a whole
// statement can also be split: on a variable bend2 still lets a match
// scrutinize there, or on two of them, the tool writes the match with a hole
// in every case and fills each case as a hole of its own (bend2 says what
// each case's goal and context are; a case of a recursive constructor gets
// its induction hypotheses). Cases may be split again, up to --split-depth.
//
// The strategies share the hole's time budget by rounds: every search of a
// round gets the same slice of time, and the slice grows from round to
// round, so a quick proof by induction is not starved by a direct search
// that never ends, nor the reverse. What a round settles is kept.
//
// Before any search, a goal that is an equation is offered {==}: bend2
// computes both sides itself, with its literals and its native arithmetic,
// which the search's own evaluator only approximates.
//
// Every term kept was spliced into the file and accepted by bend2.

import * as fs from "node:fs";
import * as path from "node:path";

import { B, type Err } from "./bend.ts";
import { engine_run, type EngineCtl, type EngineOptions, type EngineResult } from "./engine.ts";
import type { IRSpine } from "./ir.ts";
import { forward_steps, type Cases, type Forward } from "./forward.ts";
import { MARK, TODO, holes_scan, probe, visible, type HoleInfo, type Probe } from "./holes.ts";
import { ModelError, type Model } from "./model.ts";
import { names_taken, problem_build, solution_show, type Options, type Problem } from "./problem.ts";
import { HOLE, ask_again, ask_first, ask_open, ask_refused, primer, reply_term, type HoleWords, type Open } from "./refine.ts";
import { refute, refute_goal } from "./refute.ts";
import { simp_goal } from "./simp.ts";
import { Unsupported } from "./translate.ts";
import type { Checked, Workspace } from "./workspace.ts";

export type SolveOptions = Options & {
  timeout: number;       // seconds per hole
  count: number;         // candidates checked per search
  pairs: boolean;        // splits on two variables at once
  split_depth: number;   // nested case splits
  simp: boolean;         // rewriting with the equations at hand
  forward: boolean;      // steps on the hypotheses before the search (forward.ts)
  engine: Omit<EngineOptions, "timeout" | "count">;
  verbose: boolean;
  dump: string | null;   // a directory for the problems, as JSON
  refine: Refine | null; // partial proofs by a language model, for the holes the search leaves (refine.ts)
};

export type Refine = {
  model: Model;
  rounds: number;        // answers asked of the model, per hole
  alone: boolean;        // no search at all, before the model or on the holes of its terms (--refine-alone)
  down: string | null;   // why the model can no longer be asked, once it cannot
};

export type Status = "filled" | "refused" | "not found" | "unsupported" | "error";

// How a hole was filled: by {==} alone, by matches, {==} and rewriting with
// no search, by a search, or by a model's partial proof whose holes were
// filled in those ways.
export type How = "evaluation" | "rewriting" | "search" | "refinement";

// Why a hole was not: its def's statement is false at an instance; the time
// ran out with the search still going; every term in the search space was
// tried; bend2 refused every term found; the hole has no goal; the goal is
// outside what is translated; bend2 does not get to the hole.
// bend2 checks the file in fewer seconds than this: a hole more costs little
const QUICK = 0.02;

// a problem of more bytes (as JSON) than this is not searched twice at once
const LARGE = 4 << 20;

export type Reason = "false" | "timeout" | "exhausted" | "refused" | "no goal" | "unsupported" | "unreached";

export type Report = {
  status: Status;
  how: How | null;
  reason: Reason | null;
  goal: string | null;
  term: string | null;
  message: string | null;
  seconds: number;
  candidates: number;
  searches: number;
  steps: number;
  // with --refine: the model's answers for the hole, what came of them in
  // words, and for a hole not filled the best partial proof bend2 accepts
  // (a term with ?TODOs, none of them known to have no proof)
  asks: number;
  refine: string | null;
  partial: string | null;
};

// A hole, as the text before and after it.
type Site = { pre: string; post: string };

// (`what`, `spent`: a split that is not a match on variables says what it
// is, and which hypotheses it consumes)
type Split = { vars: number[]; skel: string; holes: number[]; ok: boolean | null; what?: string; spent?: string[] };

type State = {
  probe: Probe;
  problem: Problem | Unsupported | null;
  taken: Set<string>;
  // where bend2 fails with the hole left as ?TODO, if it does
  // (only what a later check is compared with: the whole check holds
  // bend2's book of the package, once more for every hole visited)
  baseline: { spn: Err["spn"]; err: Err | null };
  def: string | null;
  live: boolean;         // bend2 counts uses at the hole
  skips: number;         // terms of the last search with no spelling
  solution: string | null;
  dead: boolean;
  refl: boolean;         // {==} was offered
  cex: boolean;          // the goal was evaluated at small values of the context
  // the goal rewritten, as a proof around one hole (null: nothing to rewrite)
  simp: { skel: string; hole: number; ok: boolean | null; spent: number[] } | null | undefined;
  // the steps on the hypotheses that can be taken here: the first one bend2
  // accepts stands, and the search goes on at the hole it leaves
  forward: Array<Forward & { ok: boolean | null }> | undefined;
  exhausted: boolean;
  // The problem with the premises the goal and the context name, and the
  // ones asked for, when the whole file's make a larger one: it is searched
  // first. Canonical goes by size, and every def offered is one more choice
  // at every hole, so the file's defs can put a short proof out of reach.
  // (undefined: not built yet; it is built at the first search, and not at
  // all where the whole problem took long to build or bend2 takes long over
  // the file: a second problem, and the checks of its terms, would cost the
  // hole the time a search of it could save)
  narrow: Problem | null | undefined;
  built: number;              // the seconds the whole problem took to build
  narrow_out: boolean;        // that search found all it has
  narrow_plain_out: boolean;  // and its search with no side goals
  // the search with no side goals found all it has
  plain_out: boolean;
  // two engines side by side ran out of memory here: one from now on
  lone: boolean;
  tried: number;
  refused: Set<string>;
  // candidates with side goals that are not proved yet, nor known to fail
  pending: Set<string>;
  splits: Split[] | null;
};

class TimeUp {}

function is_stmt(s: Site): boolean {
  return /(^|\n)[ \t]*$/.test(s.pre) && /^[ \t]*(#[^\n]*)?(\n|$)/.test(s.post);
}

function indent(s: Site): number {
  return s.pre.length - (s.pre.lastIndexOf("\n") + 1);
}

// The constructors of the goal's datatype that `{==}` in every field fills:
// each field an equation, both sides the same value.
function trivial(info: HoleInfo): string[] {
  const out: string[] = [];
  try {
    const G = B.term_force(B.term_wnf(info.book, info.goal));
    if (G.$ !== "ADT") {
      return out;
    }
    for (const ctr of B.book_adt(info.book, G, info.ctx).c) {
      let tel = B.tele_fill(info.book, ctr.T, G.x, info.ctx);
      let ok = ctr.n > 0;
      for (let j = 0; ok && j < ctr.n; j++) {
        const all = B.tele_head(info.book, tel, info.ctx);
        const F = B.term_force(B.term_wnf(info.book, all.A));
        ok = all.q.$ !== "None" && F.$ === "Eql" && B.term_compare("EQ", info.book, F.a, F.b, info.bnd.length);
        tel = all.B(B.Rfl());
      }
      if (ok) {
        out.push(B.name_show(info.file, ctr.k) + "{" + Array.from({ length: ctr.n }, () => "{==}").join(", ") + "}");
      }
    }
  } catch (e) {
    // a goal bend2 cannot evaluate: nothing is offered
    if (!(e instanceof RangeError) && !(typeof e === "object" && e !== null && (e as { $?: string }).$ === "Err")) {
      throw e;
    }
  }
  return out;
}

export class Solver {
  private readonly states = new Map<string, State>();
  private deadline = 0;
  private candidates = 0;
  private refusals = 0;
  private searches = 0;
  private steps = 0;
  // what bend2 said of the last term it refused, printed when asked for
  private refusal: () => string | null = () => null;
  private get last_refusal(): string | null {
    return this.refusal();
  }
  private dumps = 0;
  // the holes rewriting left, each with the linear variables the proof
  // around it consumes: they are not rewritten again
  private readonly rewritten = new Map<string, Set<number>>();
  // the steps already taken on the way to a hole
  private readonly forwarded = new Map<string, Set<string>>();
  // and the hypotheses those steps consumed
  private readonly spent = new Map<string, Set<string>>();
  // the holes that are side goals of a candidate: they leave none themselves
  private readonly inner = new Set<string>();
  // whether uses count at a hole, where it is known without asking bend2
  private readonly lives = new Map<string, boolean>();
  // where bend2 fails with the first hole left as ?TODO
  private first: { spn: Err["spn"]; err: Err | null; books: Array<HoleInfo["book"] | undefined> } | null = null;
  // bend2 checks the file in under a tenth of a second
  private cheap = false;
  // and in a few milliseconds
  private quick = false;
  private per = 0;   // the seconds bend2 takes to check the file
  // above zero under a step whose hole waits with its matches (see solve)
  private hold = 0;
  // the variables in scope where the outermost of those steps was taken:
  // the others are the fields the steps opened
  private opened = new Set<string>();
  // no step that leaves a hole is taken: the first part of the first pass
  private bare = false;
  // bend2's book at the first hole visited, for every hole of its def
  private shared: { def: string; book: HoleInfo["book"] } | null = null;

  constructor(private readonly ws: Workspace, private readonly file: string, private readonly o: SolveOptions) {}

  private log(msg: string): void {
    if (this.o.verbose) {
      process.stderr.write(msg + "\n");
    }
  }

  private remaining(): number {
    return (this.deadline - performance.now()) / 1000;
  }

  private tick(): void {
    if (this.remaining() <= 0) {
      throw new TimeUp();
    }
  }

  // An error bend2 raises because a hole is still open somewhere: one side of
  // the comparison it could not make is, or holds, a ?TODO.
  private open(e: Err): boolean {
    const bnd = B.ctx_scope(e.ctx);
    const has = (x: Err["exp"] | undefined): boolean =>
      x !== undefined && typeof x !== "string" && B.expr_show(e.bok, x, bnd, e.spn?.file).includes(TODO);
    try {
      return has(e.exp) || has(e.obs);
    } catch (x) {
      // too deep to print: not known to be about a hole
      if (x instanceof RangeError) {
        return false;
      }
      throw x;
    }
  }

  // Whether bend2 takes `text` at the site: the file checks; or it stops at
  // a comparison a hole still open blocks (a def below the hole computes with
  // the hole's def, as a program's examples do); or it stops at an error
  // that is not about holes and was there before.
  //
  // `past`: only if bend2 got past the text (the file checks, or it stops
  // further down): a comparison a hole blocks at the text itself says
  // nothing of it.
  private async accept(site: Site, st: State, text: string, past: boolean = false): Promise<boolean> {
    this.tick();
    const c = await this.ws.check_with(this.file, site.pre + text + site.post);
    // (the text of a failure is made when read: it is not read here)
    if (c.err === null && c.fail === null) {
      return true;
    }
    if (past) {
      const at = c.err?.spn;
      const here = st.baseline.spn;
      return c.err !== null && this.open(c.err) && at !== undefined && here !== undefined
        && at.file.ns === here.file.ns && at.beg >= site.pre.length + text.length;
    }
    if (c.err !== null && this.open(c.err)) {
      return true;
    }
    const b = st.baseline.err;
    const same = (x: Err, y: Err): boolean => {
      try {
        return B.err_show({ ...x, spn: undefined }) === B.err_show({ ...y, spn: undefined });
      } catch (z) {
        if (z instanceof RangeError) {
          return false;
        }
        throw z;
      }
    };
    if (b !== null && c.err !== null && !this.open(b) && b.def === c.err.def && b.def !== st.def
      && b.spn !== undefined && c.err.spn !== undefined && b.spn.file.ns === c.err.spn.file.ns && same(b, c.err)) {
      return true;
    }
    this.refusal = () => c.fail;
    return false;
  }

  private async state(site: Site): Promise<State> {
    const key = site.pre + "\u0000" + site.post;
    let st = this.states.get(key);
    if (st === undefined) {
      this.tick();
      const mark = await this.ws.check_with(this.file, site.pre + "?" + MARK + site.post);
      const pr = probe(mark);
      this.tick();
      // Where bend2 fails with the hole left open is asked once, at the
      // first hole: the holes under it (a case, a step's, a side goal) are
      // in the same def, and an error of the file's outside it is the same
      // for them.
      let first = this.first;
      if (first === null) {
        this.tick();
        const whole = await this.ws.check_with(this.file, site.pre + TODO + site.post);
        // an error of the file's that is not the hole's def's is compared
        // with the ones candidates end at: it alone is kept whole
        first = {
          spn: whole.err?.spn,
          err: whole.err !== null && whole.err.def !== (pr.ok ? pr.info.def : null) ? whole.err : null,
          books: [whole.book, whole.err?.bok],
        };
        this.first = first;
      }
      const baseline = { spn: first.spn, err: first.err };
      // The book at a hole is the book at any other hole of the same def,
      // up to that def's own body: one is kept for all of them.
      if (pr.ok) {
        if (this.shared === null) {
          this.shared = { def: pr.info.def, book: pr.info.book };
        } else if (this.shared.def === pr.info.def) {
          pr.info.book = this.shared.book;
        }
      }
      // Every term and every place of a check leads back to its book (a
      // span names its file, whose parse holds the book), so whatever of a
      // hole is kept would keep the whole package as bend2 read it for
      // that one check. The books of these checks are emptied instead: what
      // is kept of them is evaluated in the shared one.
      for (const b of [mark.book, mark.err?.bok, ...(first.err === null ? first.books.splice(0) : [])]) {
        if (b !== undefined && b !== this.shared?.book) {
          b.tlds = {};
          b.ctrs = {};
          b.order = [];
          b.tmps = {};
        }
      }
      st = {
        probe: pr, problem: null, taken: new Set(), baseline, def: pr.ok ? pr.info.def : null, live: false, skips: 0,
        solution: null, dead: !pr.ok, refl: false, cex: false, simp: undefined, forward: undefined, exhausted: false, narrow: undefined, built: 0, narrow_out: false, narrow_plain_out: false, plain_out: false, lone: false, tried: 0, refused: new Set(), pending: new Set(), splits: null,
      };
      if (pr.ok) {
        const info = pr.info;
        st.taken = names_taken(info);
        // Whether the hole is where uses count: there, and only there,
        // bend2 refuses the def's own name for not being a smaller call
        // (in an erased position it goes on to compare types).
        const known = this.lives.get(key);
        if (known !== undefined) {
          // a statement after a step on the hypotheses counts as the hole
          // the step was taken at
          st.live = known;
        } else if (this.o.linear) {
          this.tick();
          const e = (await this.ws.check_with(this.file, site.pre + B.name_show(info.file, info.def) + site.post)).err;
          st.live = e !== null && typeof e.exp === "string" && e.exp.startsWith("a call smaller than")
            && e.def === info.def && e.spn !== undefined && e.spn.beg === mark.err?.spn?.beg;
        }
        try {
          const t0 = performance.now();
          st.problem = problem_build(info, this.o, st.live, this.gone(key, info), !this.inner.has(key));
          st.built = (performance.now() - t0) / 1000;
        } catch (e) {
          // what is left to refuse: a goal bend2 itself cannot evaluate
          if (e instanceof Unsupported) {
            st.problem = e;
          } else if (e instanceof RangeError) {
            st.problem = new Unsupported("a term too deep to read");
          } else if (typeof e === "object" && e !== null && (e as { $?: string }).$ === "Err") {
            st.problem = new Unsupported("a term bend2 cannot evaluate");
          } else {
            throw e;
          }
          st.exhausted = true;
        }
        this.log("  uses " + (st.live ? "are counted" : this.o.linear ? "are not counted here" : "are left to bend2"));
        if (st.problem instanceof Unsupported) {
          this.log("  outside the fragment: " + st.problem.why);
        } else {
          for (const n of st.problem.notes) {
            this.log("  note: " + n);
          }
        }
      }
      this.states.set(key, st);
    }
    return st;
  }

  // One search of the hole as it stands, for `slice` seconds.
  // (`round`: the slice of the round, where the search was given more: a
  // search that ends before its time, at its count of candidates, is run
  // again in the next round for the next ones)
  // `narrow`: the search of st.narrow, which settles nothing about the hole
  // when it ends with no term.
  private async direct(site: Site, st: State, info: HoleInfo, problem: Problem, slice: number, round: number = slice, narrow: boolean = false): Promise<void> {
    this.tick();
    const stmt = is_stmt(site);
    // With side goals the problem has every lemma with an equation to prove
    // twice, and the engine makes half the steps a second. So the problem
    // without them is searched beside it, at the speed it always had: two
    // engines, their terms taken one at a time, the memory and the threads
    // shared out.
    // A problem too large for that (megabytes of definitions take the
    // engine its whole memory to hold once) is searched without side goals
    // only, by one engine, and so is one a pair ran out of memory on.
    problem.bytes ??= JSON.stringify(problem.decl).length;
    const lone = problem.plain !== null && (st.lone || problem.bytes > LARGE);
    const both = problem.plain !== null && !(narrow ? st.narrow_plain_out : st.plain_out) && !lone;
    const decls = problem.plain === null ? [problem.decl] : lone ? [problem.plain] : both ? [problem.plain, problem.decl] : [problem.decl];
    if (this.o.dump !== null) {
      fs.mkdirSync(this.o.dump, { recursive: true });
      for (const decl of decls) {
        fs.writeFileSync(path.join(this.o.dump, info.def.replace(/[^A-Za-z0-9_.]/g, "_") + "." + String(this.dumps++) + ".json"), JSON.stringify(decl));
      }
    }
    this.searches += 1;
    let checked = 0;
    let skips = 0;
    // the side goals of this search's candidates share half its time, an
    // eighth of it each (the next round, four times longer, comes back to
    // the ones still open); in a round too short for a search of their own
    // they get what costs none
    let aside = slice / 2;
    const key = site.pre + "\u0000" + site.post;
    const on_term = async (term: IRSpine): Promise<boolean> => {
      const text = solution_show(problem, info, st.taken, term, stmt);
      if (text === null) {
        skips += 1;
        return false;
      }
      if (st.refused.has(text)) {
        return false;
      }
      if (text.includes(TODO)) {
        // a lemma used, its equations left to prove: each is a hole, filled
        // in order (the ones before it filled) by all but a search that
        // leaves side goals of its own
        if (aside <= 0) {
          skips += 1;
          return false;
        }
        if (!st.pending.has(text)) {
          this.log("    candidate: " + text);
          if (!(await this.accept(site, st, text))) {
            st.refused.add(text);
            return false;
          }
          st.pending.add(text);
        }
        const t0 = performance.now();
        let full = text;
        let dead = false;
        for (let off = full.indexOf(TODO); off >= 0 && !dead; off = full.indexOf(TODO)) {
          const cs: Site = { pre: site.pre + full.slice(0, off), post: full.slice(off + TODO.length) + site.post };
          const ck = cs.pre + "\u0000" + cs.post;
          this.inner.add(ck);
          this.inherit(key, cs);
          this.lives.set(ck, st.live);
          const sub = await this.solve(cs, this.o.split_depth, slice / 8 < 0.05 ? 0 : Math.min(aside, slice / 8), true);
          if (sub === null) {
            dead = (await this.state(cs)).dead;
            break;
          }
          full = full.slice(0, off) + sub + full.slice(off + TODO.length);
        }
        aside -= (performance.now() - t0) / 1000;
        if (full.includes(TODO)) {
          if (dead) {
            st.pending.delete(text);
            st.refused.add(text);
          }
          return this.remaining() <= 0;
        }
        this.candidates += 1;
        checked += 1;
        this.log("    candidate, its side goals proved: " + full);
        if (await this.accept(site, st, full)) {
          st.solution = full;
          return true;
        }
        st.pending.delete(text);
        st.refused.add(text);
        this.refusals += 1;
        return checked >= this.o.count || this.remaining() <= 0;
      }
      this.candidates += 1;
      checked += 1;
      this.log("    candidate: " + text);
      if (await this.accept(site, st, text)) {
        st.solution = text;
        return true;
      }
      st.refused.add(text);
      const said = (): void => {
        if (this.o.verbose) {
          this.log("      refused: " + (this.last_refusal ?? "").split("\n").slice(1, 3).map((l) => l.replace(/^- /, "").replace(/\s+/g, " ")).join("; "));
        }
      };
      said();
      // a lambda's variable used twice: bend2 wants the lambda marked
      if ((this.last_refusal ?? "").includes("(consumed more than once)")) {
        const marked = solution_show(problem, info, st.taken, term, stmt, true);
        if (marked !== null && marked !== text && !st.refused.has(marked)) {
          this.log("    candidate: " + marked);
          if (await this.accept(site, st, marked)) {
            st.solution = marked;
            return true;
          }
          st.refused.add(marked);
          said();
        }
      }
      this.refusals += 1;
      return checked >= this.o.count || this.remaining() <= 0;
    };
    const eo: EngineOptions = {
      ...this.o.engine, timeout: Math.min(slice, this.remaining()), count: this.o.count + st.refused.size + st.pending.size + st.skips,
      max_mem: both ? Math.max(64, Math.floor(this.o.engine.max_mem / 2)) : this.o.engine.max_mem,
      // (and the threads: two engines with all of them each get in each
      // other's way, and make half the steps)
      threads: both ? Math.max(1, Math.floor(this.o.engine.threads / 2)) : this.o.engine.threads,
    };
    const ctls: EngineCtl[] = decls.map(() => ({ stop: null }));
    let turn: Promise<unknown> = Promise.resolve();
    let halted = false;
    const taken = (i: number) => (term: IRSpine): Promise<boolean> => {
      const mine = turn.then(async () => {
        if (halted) {
          return true;
        }
        // (one that throws, the hole's time being up, ends the other too)
        let stop = true;
        try {
          stop = await on_term(term);
        } finally {
          if (stop) {
            halted = true;
            ctls.forEach((c, j) => j === i || c.stop === null ? undefined : c.stop());
          }
        }
        return stop;
      });
      turn = mine.catch(() => undefined);
      return mine;
    };
    // (the search has given its count of candidates when one engine has:
    // the other does not run on to the end of the slice)
    const rs = await Promise.allSettled(decls.map((d, i) => engine_run(d, eo, taken(i), ctls[i]).then((x) => {
      if (x.done === "count") {
        halted = true;
        ctls.forEach((c, j) => j === i || c.stop === null ? undefined : c.stop());
      }
      return x;
    })));
    const runs: EngineResult[] = [];
    for (const x of rs) {
      if (x.status === "rejected") {
        throw x.reason;
      }
      runs.push(x.value);
    }
    const r = runs[runs.length - 1];
    const show = (x: EngineResult): string => x.done + (x.error === undefined ? "" : ": " + x.error) + ", " + String(x.found) + " terms, " + String(x.steps) + " steps";
    for (const x of runs) {
      this.steps += x.steps;
    }
    st.skips = Math.max(st.skips, skips);
    this.log("  search (" + slice.toFixed(2) + "s" + (narrow ? ", the premises the goal names" : "") + "): " + (both ? show(runs[0]) + "; with side goals: " : "") + show(r));
    if (narrow) {
      if (both && runs[0].done === "exhausted") {
        st.narrow_plain_out = true;
      }
      if (runs.some((x) => x.done === "memory") || ((r.done === "exhausted" || r.done === "error") && st.pending.size === 0) || r.done === "error") {
        st.narrow_out = true;
      }
      return;
    }
    st.tried = round;
    if (both && runs[0].done === "exhausted") {
      st.plain_out = true;
    }
    if (both && runs.some((x) => x.done === "memory")) {
      st.lone = true;
    }
    if (st.solution === null && (r.done === "exhausted" || r.done === "error") && (st.pending.size === 0 || r.done === "error")) {
      // nothing more will come of this search, however long it runs
      st.exhausted = true;
      if (r.done === "error") {
        const why = "Canonical refused the problem: " + String(r.error);
        this.refusal = () => why;
      }
    }
  }

  // The matches the hole can open: on one open variable, or on two.
  private splits(site: Site, st: State, info: HoleInfo): Split[] {
    const ctx = info.ctx;
    const book = info.book;
    const ind = indent(site);
    const ctrs = (i: number) => {
      const a = info.vars.find((v) => v[0] === i);
      if (a === undefined || a[1].q.$ === "None" || !visible(info, i)) {
        return null;
      }
      try {
        const A = B.term_force(B.term_wnf(book, a[1].T));
        if (A.$ !== "ADT") {
          return null;
        }
        const cs = B.book_adt(book, A, ctx).c;
        return cs.length > 8 ? null : cs.map((ctr) => {
          const fields: string[] = [];
          let tel = B.tele_fill(book, ctr.T, A.x, ctx);
          for (let j = 0; j < ctr.n; j++) {
            const all = B.tele_head(book, tel, ctx);
            fields.push(all.k);
            tel = all.B(B.Var(all.k, info.bnd.length + j));
          }
          return { ctr, fields };
        });
      } catch {
        return null;
      }
    };
    type Ctrs = NonNullable<ReturnType<typeof ctrs>>;
    const pattern = (x: string, c: Ctrs[number], used: Set<string>): string => {
      const names = c.fields.map((f) => {
        const base = c.ctr.k === "Succ" && c.ctr.f === "Nat" ? (x.length === 1 ? x + "p" : "p")
          : /^[A-Za-z]/.test(f) ? f[0] : "x";
        let name = base;
        for (let n = 1; used.has(name) || st.taken.has(name); n++) {
          name = base + String(n);
        }
        used.add(name);
        return name;
      });
      if (c.ctr.f === "Nat" && c.ctr.k === "Zero") {
        return "0n";
      }
      if (c.ctr.f === "Nat" && c.ctr.k === "Succ") {
        return "1n+" + names[0];
      }
      if (c.ctr.f === "List" && c.ctr.k === "Nil") {
        return "[]";
      }
      if (c.ctr.f === "List" && c.ctr.k === "Con") {
        return names[0] + " <> " + names[1];
      }
      return B.name_show(info.file, c.ctr.k) + "{" + names.join(", ") + "}";
    };
    const sp = (n: number) => " ".repeat(n);
    const build = (vars: number[], cs: Ctrs[]): Split => {
      let rows: Array<Ctrs[number][]> = [[]];
      for (const c of cs) {
        rows = rows.flatMap((r) => c.map((x) => r.concat([x])));
      }
      let skel = "match " + vars.map((i) => info.bnd[i]).join(", ") + ":";
      const holes: number[] = [];
      for (const row of rows) {
        const used = new Set(info.bnd);
        skel += "\n" + sp(ind + 2) + "case " + row.map((c, j) => pattern(info.bnd[vars[j]], c, used)).join(", ") + ":\n" + sp(ind + 4);
        holes.push(skel.length);
        skel += TODO;
      }
      return { vars, skel, holes, ok: null };
    };
    const open = info.pending.map((i) => [i, ctrs(i)] as const).filter((x): x is readonly [number, Ctrs] => x[1] !== null);
    // a match with no case closes the goal: those first
    const out = open.filter((x) => x[1].length === 0).concat(open.filter((x) => x[1].length > 0)).map(([i, c]) => build([i], [c]));
    if (this.o.pairs && open.length <= 4) {
      for (let a = 0; a < open.length; a++) {
        for (let b = a + 1; b < open.length; b++) {
          if (open[a][1].length * open[b][1].length <= 16 && open[a][1].length > 0 && open[b][1].length > 0) {
            out.push(build([open[a][0], open[b][0]], [open[a][1], open[b][1]]));
          }
        }
      }
    }
    return out;
  }

  // Tries to fill the site, every search bounded by `slice` seconds (none
  // at all when it is 0).
  // `sub`: the hole is one a step left, and the hole it came from has more
  // to try.
  private async solve(site: Site, depth: number, slice: number, sub: boolean = false): Promise<string | null> {
    this.tick();
    const st = await this.state(site);
    if (st.solution !== null || st.dead || !st.probe.ok) {
      return st.solution;
    }
    const info = st.probe.info;
    if (this.o.verbose) {
      let goal = "a goal too deep to print";
      try {
        goal = B.expr_show(info.book, info.goal, info.bnd.slice(), info.file);
      } catch {}
      this.log("hole in " + B.name_show(info.file, info.def) + " (depth " + String(depth) + "): " + goal);
    }
    // A goal that is false at values of the hole's variables has no proof.
    // (The statement itself, the hole a def opens with, is fill's to judge.)
    if (!st.cex) {
      st.cex = true;
      if ((depth > 0 || sub) && refute_goal(info)) {
        this.log("  false at an instance: nothing fills it");
        st.dead = true;
        return null;
      }
    }
    // (a flag is set once its attempt is over: time may run out inside one,
    // and the first round's time is short)
    if (!st.refl) {
      let eq = false;
      try {
        eq = B.term_force(B.term_wnf(info.book, info.goal)).$ === "Eql";
      } catch {}
      if (eq) {
        // not one of the search's candidates unless it is the answer
        this.log("    first: {==}");
        if (await this.accept(site, st, "{==}", true)) {
          this.candidates += 1;
          st.solution = "{==}";
          return st.solution;
        }
        st.refused.add("{==}");
      }
      // and a constructor of the goal whose fields are all equations that
      // hold by evaluation: the search would write their sides out, a
      // literal as its successors
      for (const text of eq ? [] : trivial(info)) {
        this.log("    first: " + text);
        if (await this.accept(site, st, text, true)) {
          this.candidates += 1;
          st.solution = text;
          return st.solution;
        }
        st.refused.add(text);
      }
      st.refl = true;
    }
    if (st.simp === undefined) {
      const r = this.o.simp && !this.rewritten.has(site.pre + "\u0000" + site.post)
        ? simp_goal(info, this.o, st.live, st.taken, is_stmt(site), this.gone(site.pre + "\u0000" + site.post, info)) : null;
      if (r !== null && r.hole === null) {
        this.log("    rewriting, " + String(r.steps) + " steps: " + r.text);
        this.candidates += 1;
        if (await this.accept(site, st, r.text)) {
          st.solution = r.text;
          return st.solution;
        }
        this.refusals += 1;
        if (this.o.verbose) {
          this.log("      refused: " + (this.last_refusal ?? "").split("\n").slice(1, 3).map((l) => l.replace(/^- /, "").replace(/\s+/g, " ")).join("; "));
        }
      } else if (r !== null) {
        this.log("    rewriting, " + String(r.steps) + " steps, to a goal: " + r.text);
      }
      st.simp = r !== null && r.hole !== null ? { skel: r.text, hole: r.hole, ok: null, spent: r.spent } : null;
    }
    if (st.splits === null) {
      st.splits = depth < this.o.split_depth && is_stmt(site) ? this.splits(site, st, info) : [];
    }
    // the steps on the hypotheses: a step that stands is where the search
    // goes on, in place of this hole's own
    const key = site.pre + "\u0000" + site.post;
    if (st.forward === undefined) {
      const cases: Cases[] = [];
      st.forward = this.o.forward && is_stmt(site)
        ? forward_steps(info, st.taken, indent(site), this.forwarded.get(key) ?? new Set(), this.spent.get(key) ?? new Set(), cases).map((f) => ({ ...f, ok: null })) : [];
      // the cases of a recursive call's result, after the matches
      if (depth < this.o.split_depth) {
        st.splits = st.splits.concat(cases.map((c) => ({ vars: [], skel: c.text, holes: c.holes, ok: null, what: c.what, spent: c.spent })));
      }
    }
    // The hole's own search comes before its steps, and goes on beside one
    // that stands: a step may take apart the very hypothesis a lemma wants
    // whole, and each step is a hole more for bend2 to check, which in a
    // large package is where the time goes. Only a hole a step led to waits
    // for its own steps: if one stands, the search is left to the hole at
    // the end of them.
    const search = async (alone: boolean): Promise<void> => {
      if (st.problem !== null && !(st.problem instanceof Unsupported) && !st.exhausted && st.tried < slice) {
        // the goal's own premises first, for a quarter of the slice
        if (st.narrow === undefined) {
          st.narrow = null;
          if (!this.o.only_premises && this.o.narrow && st.built < 0.5 && this.per < 1) {
            try {
              const n = problem_build(info, { ...this.o, only_premises: true }, st.live, this.gone(key, info), !this.inner.has(key));
              st.narrow = (n.decl.typ?.lets.length ?? 0) < (st.problem.decl.typ?.lets.length ?? 0) ? n : null;
            } catch {
              st.narrow = null;
            }
          }
        }
        if (st.narrow !== null && !st.narrow_out && slice > 0) {
          await this.direct(site, st, info, st.narrow, slice / 4, slice, true);
          if (st.solution !== null || this.remaining() <= 0) {
            return;
          }
        }
        // with nothing else to try, the search may as well take all the time
        await this.direct(site, st, info, st.problem, alone && (st.splits ?? []).length === 0 && st.simp === null && depth === 0 && !sub ? this.remaining() : slice, slice);
      }
    };
    const led = this.forwarded.has(key);
    // (a step that closes the goal costs one check: those first)
    const steps = st.forward.filter((f) => f.hole === null).concat(st.forward.filter((f) => f.hole !== null));
    let stands = false;
    let stood: { text: string; hole: number; cs: Site; fail: () => void } | null = null;
    let searched = false;
    let waiting = false;
    for (const f of steps) {
      if (f.ok === false) {
        continue;
      }
      if (f.hole !== null && !led && !searched) {
        searched = true;
        await search(false);
        if (st.solution !== null) {
          return st.solution;
        }
      }
      // where bend2 takes long over the file, the first round is the
      // hole's own search and its matches, as it was before there were
      // steps: every step is a hole more to check
      if (f.hole !== null && (this.bare || (!this.quick && slice > 0 && slice < 1))) {
        waiting = true;
        continue;
      }
      if (f.ok === null) {
        if (f.hole === null) {
          this.candidates += 1;
        }
        f.ok = await this.accept(site, st, f.text);
        if (this.o.verbose) {
          this.log("  " + f.what + (f.ok ? "" : ": bend2 refuses it\n      " + f.text.split("\n")[0] + "\n      "
            + (this.last_refusal ?? "").split("\n").slice(1, 3).map((l) => l.replace(/^- /, "").replace(/\s+/g, " ")).join("; ")));
        }
        if (!f.ok) {
          if (f.hole === null) {
            this.refusals += 1;
          }
          continue;
        }
      }
      if (f.hole === null) {
        st.solution = f.text;
        return st.solution;
      }
      const cs: Site = { pre: site.pre + f.text.slice(0, f.hole), post: f.text.slice(f.hole + TODO.length) + site.post };
      this.forwarded.set(cs.pre + "\u0000" + cs.post, new Set([...(this.forwarded.get(key) ?? []), f.tag]));
      this.spent.set(cs.pre + "\u0000" + cs.post, new Set([...(this.spent.get(key) ?? []), ...f.spent]));
      if (is_stmt(cs)) {
        this.lives.set(cs.pre + "\u0000" + cs.post, st.live);
      }
      // The matches under a step wait for this hole's own: a step opens
      // fields, each one more variable to match on, and the proof by a
      // match on a variable that was there before is found here first.
      // (The hole a chain of steps starts at holds them back; it comes back
      // to the chain below, once its own matches are tried.)
      // What does not wait: a match on one of the fields the steps opened,
      // which is often what the step was for.
      const held = !led;
      if (held) {
        if (this.hold === 0) {
          this.opened = new Set(info.bnd);
        }
        this.hold += 1;
      }
      let s: string | null;
      try {
        s = await this.solve(cs, depth, slice, sub || st.splits.length > 0);
      } finally {
        if (held) {
          this.hold -= 1;
        }
      }
      if (s !== null) {
        const text = f.text.slice(0, f.hole) + s + f.text.slice(f.hole + TODO.length);
        if (await this.accept(site, st, text)) {
          st.solution = text;
          return text;
        }
        f.ok = false;
      } else if ((await this.state(cs)).dead) {
        f.ok = false;
      } else {
        stands = true;
        stood = { text: f.text, hole: f.hole, cs, fail: () => { f.ok = false; } };
        break;
      }
    }
    const own = !stands || !led;
    if (own && !searched) {
      await search(!stands && !waiting);
      if (st.solution !== null) {
        return st.solution;
      }
    }
    // the goal rewriting left, searched as a hole of its own
    if (own && st.simp !== null && st.simp.ok !== false) {
      const sm = st.simp;
      if (sm.ok === null) {
        sm.ok = await this.accept(site, st, sm.skel);
        if (!sm.ok) {
          this.log("    bend2 refuses the rewriting");
        }
      }
      if (sm.ok) {
        const cs: Site = { pre: site.pre + sm.skel.slice(0, sm.hole), post: sm.skel.slice(sm.hole + TODO.length) + site.post };
        this.rewritten.set(cs.pre + "\u0000" + cs.post, new Set(sm.spent));
        this.inherit(key, cs);
        const s = await this.solve(cs, Math.max(depth, 1), slice, true);
        if (s !== null) {
          const text = sm.skel.slice(0, sm.hole) + s + sm.skel.slice(sm.hole + TODO.length);
          if (await this.accept(site, st, text)) {
            st.solution = text;
            return text;
          }
          sm.ok = false;
        } else if ((await this.state(cs)).dead) {
          sm.ok = false;
        }
      }
    }
    // (a hole between two steps leaves its matches to the hole at the end
    // of them, where the fields the steps opened are all in scope)
    const mine = led && stands ? [] : this.hold > 0 ? st.splits.filter((sp) => sp.vars.length === 1 && !this.opened.has(info.bnd[sp.vars[0]])) : st.splits;
    for (const sp of mine) {
      if (sp.ok === null) {
        sp.ok = await this.accept(site, st, sp.skel);
        this.log("  " + (sp.what ?? "match on " + sp.vars.map((i) => info.bnd[i]).join(", ")) + (sp.ok ? "" : ": bend2 refuses it"));
      }
      if (!sp.ok) {
        continue;
      }
      // the cases in order, each with the ones before it filled: a def below
      // that computes through them then says something of the candidate
      let text = sp.skel;
      let done = 0;
      for (let delta = 0; done < sp.holes.length; done++) {
        const off = sp.holes[done] + delta;
        const cs: Site = { pre: site.pre + text.slice(0, off), post: text.slice(off + TODO.length) + site.post };
        this.inherit(key, cs);
        this.lives.set(cs.pre + "\u0000" + cs.post, st.live);
        if (sp.spent !== undefined) {
          this.spent.set(cs.pre + "\u0000" + cs.post, new Set([...(this.spent.get(key) ?? []), ...sp.spent]));
        }
        const s = await this.solve(cs, depth + 1, slice);
        if (s === null) {
          if ((await this.state(cs)).dead) {
            sp.ok = false;
          }
          break;
        }
        text = text.slice(0, off) + s + text.slice(off + TODO.length);
        delta += s.length - TODO.length;
      }
      if (done === sp.holes.length) {
        if (await this.accept(site, st, text)) {
          st.solution = text;
          return text;
        }
        sp.ok = false;
      }
    }
    // the step that stands again, its matches no longer held back
    if (stood !== null && !led && this.hold === 0) {
      const s = await this.solve(stood.cs, depth, slice, sub || st.splits.length > 0);
      if (s !== null) {
        const text = stood.text.slice(0, stood.hole) + s + stood.text.slice(stood.hole + TODO.length);
        if (await this.accept(site, st, text)) {
          st.solution = text;
          return text;
        }
        stood.fail();
      } else if ((await this.state(stood.cs)).dead) {
        stood.fail();
      }
    }
    st.dead = !stands && !waiting && st.exhausted && st.splits.every((sp) => sp.ok === false) && (st.simp === null || st.simp.ok === false);
    return null;
  }

  // the variables of the hole's context that the term around it consumed
  private gone(key: string, info: HoleInfo): Set<number> {
    const out = new Set(this.rewritten.get(key) ?? []);
    const names = this.spent.get(key);
    for (const [i, a] of names === undefined ? [] : info.vars) {
      if (names !== undefined && names.has(a.k) && visible(info, i)) {
        out.add(i);
      }
    }
    return out;
  }

  // a hole under `key`'s has lost the hypotheses the steps above it consumed
  private inherit(key: string, cs: Site): void {
    const up = this.spent.get(key);
    if (up !== undefined) {
      this.spent.set(cs.pre + "\u0000" + cs.post, up);
    }
  }

  // a hole as bend2 states it, in the words given to the model
  private words(info: HoleInfo, stmt: boolean): HoleWords {
    const n = info.bnd.length;
    const show = (t: HoleInfo["goal"]): string | null => {
      try {
        return B.term_show(B.term_lower(t, n), -1, info.bnd.slice(), info.file);
      } catch (e) {
        if (!(e instanceof RangeError)) {
          throw e;
        }
        return null;
      }
    };
    return {
      goal: show(info.goal),
      scope: info.vars.filter(([i]) => visible(info, i)).map(([, a]) => B.quant_show(a.q) + a.k + " : " + (show(a.T) ?? "(a type too deep to print)")),
      match: stmt ? info.pending.filter((i) => visible(info, i)).map((i) => info.bnd[i]) : null,
    };
  }

  // One hole of a partial proof, filled as a hole of its own within
  // `seconds`: what costs no search first, then the rounds.
  private async sub(cs: Site, seconds: number): Promise<string | null> {
    const end = performance.now() + seconds * 1000;
    this.deadline = end;
    try {
      for (const bare of this.o.simp && this.cheap ? [true, false] : []) {
        if (!bare && !this.o.forward) {
          break;
        }
        this.bare = bare;
        this.deadline = Math.min(end, performance.now() + Math.min(1, seconds / 8) * 1000);
        try {
          const s = await this.solve(cs, 0, 0, true);
          if (s !== null) {
            return s;
          }
        } catch (e) {
          if (!(e instanceof TimeUp)) {
            throw e;
          }
        } finally {
          this.bare = false;
          this.deadline = end;
        }
      }
      for (let slice = Math.min(0.25, seconds); ; slice *= 4) {
        const s = await this.solve(cs, 0, Math.min(slice, seconds), true);
        if (s !== null) {
          return s;
        }
        if ((await this.state(cs)).dead || slice >= seconds) {
          return null;
        }
      }
    } catch (e) {
      if (!(e instanceof TimeUp)) {
        throw e;
      }
      return this.states.get(cs.pre + "\u0000" + cs.post)?.solution ?? null;
    }
  }

  // The hole the search left open, given to the model (refine.ts): each of
  // its answers is a term for the hole that may have holes of its own.
  // bend2 checks the term as it is, then every hole of it is filled as a
  // hole of its own, all of them within the hole's --timeout once more. A
  // term bend2 refuses, or holes that stay open, go back to the model with
  // what bend2 says of them, for the next answer.
  //
  // `why`: what came of the search, in words.
  private async refine(site: Site, st: State, info: HoleInfo, why: string): Promise<{ term: string | null; partial: string | null; asks: number; note: string }> {
    const rf = this.o.refine as Refine;
    const none = (note: string, asks: number = 0, partial: string | null = null) => ({ term: null, partial, asks, note });
    if (rf.down !== null) {
      return none("the model was not asked: " + rf.down);
    }
    const stmt = is_stmt(site);
    const line = site.pre.slice(site.pre.lastIndexOf("\n") + 1);
    // the column the term's later lines start at: the hole's, or for a hole
    // inside an expression two past its line's
    const pad = stmt ? line.length : line.length - line.trimStart().length + 2;
    const text = site.pre + HOLE + site.post;
    // a term as shown: its later lines without the hole's column
    const flat = (t: string): string => t.split("\n").map((l, i) => i === 0 ? l : l.slice(Math.min(pad, l.length - l.trimStart().length))).join("\n");
    const dir = path.dirname(this.file);
    let ask = ask_first({
      name: path.basename(this.file), text, def: B.name_show(info.file, info.def),
      others: this.ws.files.filter((f) => f !== this.file).map((f) => ({ name: path.relative(dir, f), text: this.ws.get(f) })),
      base: fs.readFileSync(B.BASE_BEND, "utf8"),
      hole: this.words(info, stmt),
      why,
    });
    const chat = rf.model.open(primer());
    const dump = (round: number, what: string, body: string): void => {
      if (this.o.dump !== null) {
        fs.mkdirSync(this.o.dump, { recursive: true });
        fs.writeFileSync(path.join(this.o.dump, info.def.replace(/[^A-Za-z0-9_.]/g, "_") + ".refine" + String(round) + "." + what + ".md"), body);
      }
    };
    // (bend2's checks of a term are not what the time is for: a minute)
    const accepted = async (t: string): Promise<boolean> => {
      this.deadline = performance.now() + 60_000;
      try {
        return await this.accept(site, st, t);
      } catch (e) {
        if (!(e instanceof TimeUp)) {
          throw e;
        }
        return false;
      }
    };
    const refused = (): string => (this.last_refusal ?? "").split("\n").slice(1, 3).map((l) => l.replace(/^- /, "").replace(/\s+/g, " ")).join("; ");
    let asks = 0;
    let note = "";
    let said = "";
    let best: { text: string; open: number } | null = null;
    // what is said of a hole the answers did not fill
    const left = (): string => note + (said === "" ? "" : "; the model adds: " + said);
    for (let round = 1; round <= rf.rounds; round++) {
      this.log("  asking " + rf.model.name + ", answer " + String(round) + " of " + String(rf.rounds));
      dump(round, "ask", ask);
      let reply: string;
      try {
        reply = await chat.say(ask);
      } catch (e) {
        if (!(e instanceof ModelError)) {
          throw e;
        }
        // no later hole waits for a model that does not answer
        rf.down = e.why;
        return none((asks === 0 ? "the model could not be asked: " : left() + "; then the model could not be asked: ") + e.why, asks, best?.text ?? null);
      }
      asks += 1;
      dump(round, "answer", reply);
      const read = reply_term(reply, pad);
      if (!read.ok) {
        said = "";
        this.log("    the answer is not a term: " + read.why);
        note = "the model's last answer was not a term (" + read.why + ")";
        ask = ask_again(read.why);
        continue;
      }
      const skel = read.term;
      said = read.said;
      this.log("    its term:\n" + flat(skel).split("\n").map((l) => "      " + l).join("\n"));
      this.candidates += 1;
      if (!await accepted(skel)) {
        this.refusals += 1;
        this.log("    bend2 refuses it: " + refused());
        note = "bend2 refused the model's last term";
        ask = ask_refused(this.last_refusal);
        continue;
      }
      // each hole in order, with the ones before it filled: the time left is
      // shared among the holes still to try
      const holes = holes_scan(skel);
      const end = performance.now() + this.o.timeout * 1000;
      let term = skel;
      const open: Open[] = [];
      let dead = false;
      for (let i = 0, delta = 0; i < holes.length; i++) {
        const off = holes[i] + delta;
        const cs: Site = { pre: site.pre + term.slice(0, off), post: term.slice(off + TODO.length) + site.post };
        const seconds = Math.max(0.5, (end - performance.now()) / 1000 / (holes.length - i));
        let s: string | null = null;
        if (!rf.alone) {
          s = await this.sub(cs, seconds);
        } else {
          // (the goal there, for the model, and nothing else)
          this.deadline = performance.now() + 60_000;
          try {
            await this.state(cs);
          } catch (e) {
            if (!(e instanceof TimeUp)) {
              throw e;
            }
          }
        }
        if (s !== null) {
          term = term.slice(0, off) + s + term.slice(off + TODO.length);
          delta += s.length - TODO.length;
          continue;
        }
        const cst = this.states.get(cs.pre + "\u0000" + cs.post);
        if (cst === undefined) {
          open.push({ hole: null, why: "bend2 did not get to this hole in time." });
          continue;
        }
        if (!cst.probe.ok) {
          dead = true;
          open.push({ hole: null, why: "bend2 has no goal for a hole here: " + cst.probe.why.split("\n")[0] });
          continue;
        }
        const words = this.words(cst.probe.info, is_stmt(cs));
        if (rf.alone) {
          open.push({ hole: words, why: "No search is run in this run: this step is yours to write." });
        } else if (cst.dead && refute_goal(cst.probe.info)) {
          dead = true;
          open.push({ hole: words, why: "This goal is false at an instance of the variables in scope: nothing proves it, so the step that led here has to change." });
        } else if (cst.dead) {
          open.push({ hole: words, why: "The search tried every term it can build here: the goal needs a step it does not take." });
        } else {
          open.push({ hole: words, why: "The search found no term here in " + seconds.toFixed(0) + "s." });
        }
      }
      this.log("    bend2 accepts it; " + String(holes.length - open.length) + " of " + String(holes.length) + " holes filled");
      if (open.length === 0) {
        // whole: the file must check with it, as with any term kept
        if (await accepted(term)) {
          return { term, partial: null, asks, note: "" };
        }
        this.log("    filled, bend2 refuses it: " + refused());
        note = "bend2 refused the model's last term once its holes were filled";
        ask = ask_refused(this.last_refusal);
        continue;
      }
      note = String(open.length) + " of the " + String(holes.length) + " holes of the model's last term stayed open";
      // the partial proof to show: no hole of it known to have no proof,
      // and as few holes as any before
      if (!dead && (best === null || open.length <= best.open)) {
        best = { text: term, open: open.length };
      }
      ask = ask_open(flat(term), holes.length, open, rf.alone);
    }
    return none(left(), asks, best?.text ?? null);
  }

  // Fills the ?TODO at `off` of `text`, the file's current text.
  async fill(text: string, off: number): Promise<Report> {
    const start = performance.now();
    this.deadline = start + this.o.timeout * 1000;
    const site: Site = { pre: text.slice(0, off), post: text.slice(off + TODO.length) };
    let term: string | null = null;
    let timed_out = false;
    let cex: string | null = null;
    try {
      // First what costs no search: {==} and rewriting, at the hole and
      // under each match it can open, for a small part of the time. Only
      // where bend2 checks the file quickly: the hole's own checks say.
      const st0 = await this.state(site);
      const per = (performance.now() - start) / 3000;
      this.per = per;
      // A statement that is false at an instance has no proof: no search.
      const alone = this.o.refine !== null && this.o.refine.alone;
      cex = st0.probe.ok && !alone ? refute(st0.probe.info) : null;
      if (alone) {
        // the hole goes to the model as it is
      } else if (cex !== null && st0.probe.ok) {
        // and no later hole is filled with it
        this.o.avoid.add(st0.probe.info.def);
        this.log("  " + cex);
      } else if (this.o.simp && per < 0.1) {
        // (and where a check is a few milliseconds, the steps on the
        // hypotheses are taken from the first round on: see solve)
        this.cheap = true;
        this.quick = per < QUICK;
        this.log("  bend2 checks the file in " + (per * 1000).toFixed(0) + " ms");
        // Twice: first with no step that leaves a hole (matches, {==} and
        // rewriting alone, where most proofs by induction end, and every
        // step is a hole more under every case), then with the steps.
        for (const bare of [true, false]) {
          if (term !== null || (!bare && !this.o.forward)) {
            break;
          }
          this.bare = bare;
          this.deadline = Math.min(start + this.o.timeout * 1000, performance.now() + Math.min(1, this.o.timeout / 8) * 1000);
          try {
            term = await this.solve(site, 0, 0);
          } catch (e) {
            if (!(e instanceof TimeUp)) {
              throw e;
            }
          } finally {
            this.bare = false;
            this.deadline = start + this.o.timeout * 1000;
          }
        }
      }
      for (let slice = Math.min(0.25, this.o.timeout); term === null && cex === null && !alone; slice *= 4) {
        term = await this.solve(site, 0, Math.min(slice, this.o.timeout));
        if ((await this.state(site)).dead || slice >= this.o.timeout) {
          break;
        }
      }
    } catch (e) {
      if (!(e instanceof TimeUp)) {
        throw e;
      }
      timed_out = true;
    }
    const st = this.states.get(site.pre + "\u0000" + site.post);
    term = term ?? st?.solution ?? null;
    let goal: string | null = null;
    if (st !== undefined && st.probe.ok) {
      const info = st.probe.info;
      try {
        goal = B.term_show(B.term_lower(info.goal, info.bnd.length), -1, info.bnd.slice(), info.file);
      } catch (e) {
        // a goal too deep to print
        if (!(e instanceof RangeError)) {
          throw e;
        }
      }
    }
    // what came of the search
    let how: How | null = term === null ? null : term === "{==}" ? "evaluation" : this.searches === 0 ? "rewriting" : "search";
    let verdict: [Status, Reason | null, string | null];
    if (term !== null) {
      verdict = ["filled", null, null];
    } else if (st === undefined) {
      verdict = ["not found", "timeout", "bend2 did not get to the hole within " + String(this.o.timeout) + "s"];
    } else if (!st.probe.ok) {
      verdict = [st.probe.status, st.probe.status === "unsupported" ? "no goal" : "unreached", st.probe.why];
    } else if (cex !== null) {
      verdict = ["not found", "false", cex];
    } else if (this.candidates > 0 && this.refusals === this.candidates) {
      // refused: bend2 took none of the terms found, not even for one case
      verdict = ["refused", "refused", this.last_refusal];
    } else if (this.o.refine !== null && this.o.refine.alone) {
      verdict = ["not found", "unreached", "no search was run (--refine-alone)"];
    } else if (st.problem instanceof Unsupported && this.searches === 0) {
      verdict = ["unsupported", "unsupported", "the goal has " + st.problem.why];
    } else {
      const out = timed_out || !st.dead;
      verdict = ["not found", out ? "timeout" : "exhausted", (out ? "no term within " + String(this.o.timeout) + "s" : "no term exists in the search space")
        + (this.refusals === 0 ? "" : "; bend2 refused " + String(this.refusals) + " of the terms found, the last with:\n" + String(this.last_refusal))];
    }
    // and of the model's partial proofs, for a hole the search left that
    // has a goal and is not known to be false
    let asks = 0;
    let note: string | null = null;
    let partial: string | null = null;
    if (term === null && this.o.refine !== null && st !== undefined && st.probe.ok && cex === null) {
      const why = this.o.refine.alone ? "it is not run in this run, and no `?TODO` of your answer is filled by it either, so answer with a whole proof, with no hole left"
        : verdict[1] === "exhausted" ? "it tried every term it can build there, and none has the goal's type"
        : verdict[1] === "refused" ? "bend2 refused every term it found"
          : verdict[1] === "unsupported" ? "it was not run, since " + String(verdict[2]) + ", which it does not read"
            : "it ran for " + String(this.o.timeout) + "s and found no term";
      const r = await this.refine(site, st, st.probe.info, why);
      asks = r.asks;
      if (r.term !== null) {
        term = r.term;
        how = "refinement";
        verdict = ["filled", null, null];
      } else {
        note = r.note;
        partial = r.partial;
      }
    }
    return {
      status: verdict[0], reason: verdict[1], goal, term, message: verdict[2], how,
      seconds: (performance.now() - start) / 1000,
      candidates: this.candidates, searches: this.searches, steps: this.steps,
      asks, refine: note, partial,
    };
  }
}
