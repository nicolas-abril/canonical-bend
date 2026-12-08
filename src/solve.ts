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
import { engine_run, type EngineOptions } from "./engine.ts";
import { forward_steps, type Forward } from "./forward.ts";
import { MARK, TODO, probe, visible, type HoleInfo, type Probe } from "./holes.ts";
import { names_taken, problem_build, solution_show, type Options, type Problem } from "./problem.ts";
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
};

export type Status = "filled" | "refused" | "not found" | "unsupported" | "error";

// How a hole was filled: by {==} alone, by matches, {==} and rewriting with
// no search, or by a search.
export type How = "evaluation" | "rewriting" | "search";

// Why a hole was not: its def's statement is false at an instance; the time
// ran out with the search still going; every term in the search space was
// tried; bend2 refused every term found; the hole has no goal; the goal is
// outside what is translated; bend2 does not get to the hole.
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
};

// A hole, as the text before and after it.
type Site = { pre: string; post: string };

type Split = { vars: number[]; skel: string; holes: number[]; ok: boolean | null };

type State = {
  probe: Probe;
  problem: Problem | Unsupported | null;
  taken: Set<string>;
  // where bend2 fails with the hole left as ?TODO, if it does
  baseline: Checked;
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
  private last_refusal: string | null = null;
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
    if (c.fail === null) {
      return true;
    }
    if (past) {
      const at = c.err?.spn;
      const here = st.baseline.err?.spn;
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
    this.last_refusal = c.fail;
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
      const baseline = await this.ws.check_with(this.file, site.pre + TODO + site.post);
      st = {
        probe: pr, problem: null, taken: new Set(), baseline, def: pr.ok ? pr.info.def : null, live: false, skips: 0,
        solution: null, dead: !pr.ok, refl: false, cex: false, simp: undefined, forward: undefined, exhausted: false, tried: 0, refused: new Set(), pending: new Set(), splits: null,
      };
      if (pr.ok) {
        const info = pr.info;
        st.taken = names_taken(info);
        // Whether the hole is where uses count: there, and only there,
        // bend2 refuses the def's own name for not being a smaller call
        // (in an erased position it goes on to compare types).
        if (this.o.linear) {
          this.tick();
          const e = (await this.ws.check_with(this.file, site.pre + B.name_show(info.file, info.def) + site.post)).err;
          st.live = e !== null && typeof e.exp === "string" && e.exp.startsWith("a call smaller than")
            && e.def === info.def && e.spn !== undefined && e.spn.beg === mark.err?.spn?.beg;
        }
        try {
          st.problem = problem_build(info, this.o, st.live, this.gone(key, info), !this.inner.has(key));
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
  private async direct(site: Site, st: State, info: HoleInfo, problem: Problem, slice: number): Promise<void> {
    this.tick();
    const stmt = is_stmt(site);
    if (this.o.dump !== null) {
      fs.mkdirSync(this.o.dump, { recursive: true });
      fs.writeFileSync(path.join(this.o.dump, info.def.replace(/[^A-Za-z0-9_.]/g, "_") + "." + String(this.dumps++) + ".json"), JSON.stringify(problem.decl));
    }
    this.searches += 1;
    let checked = 0;
    let skips = 0;
    // the side goals of this search's candidates share twice its time, an
    // eighth of it each (the next round, four times longer, comes back to
    // the ones still open)
    let aside = 2 * slice;
    const key = site.pre + "\u0000" + site.post;
    const r = await engine_run(problem.decl, {
      ...this.o.engine, timeout: Math.min(slice, this.remaining()), count: this.o.count + st.refused.size + st.pending.size + st.skips,
    }, async (term) => {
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
          const sub = await this.solve(cs, this.o.split_depth, Math.min(aside, slice / 8), true);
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
      this.refusals += 1;
      this.log("      refused: " + (this.last_refusal ?? "").split("\n").slice(1, 3).map((l) => l.replace(/^- /, "").replace(/\s+/g, " ")).join("; "));
      return checked >= this.o.count || this.remaining() <= 0;
    });
    this.steps += r.steps;
    st.tried = slice;
    st.skips = Math.max(st.skips, skips);
    this.log("  search (" + slice.toFixed(2) + "s): " + r.done + (r.error === undefined ? "" : ": " + r.error) + ", " + String(r.found) + " terms, " + String(r.steps) + " steps");
    if (st.solution === null && (r.done === "exhausted" || r.done === "error") && (st.pending.size === 0 || r.done === "error")) {
      // nothing more will come of this search, however long it runs
      st.exhausted = true;
      if (r.done === "error") {
        this.last_refusal = "Canonical refused the problem: " + String(r.error);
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
        this.log("      refused: " + (this.last_refusal ?? "").split("\n").slice(1, 3).map((l) => l.replace(/^- /, "").replace(/\s+/g, " ")).join("; "));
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
      st.forward = this.o.forward && is_stmt(site)
        ? forward_steps(info, st.taken, indent(site), this.forwarded.get(key) ?? new Set(), this.spent.get(key) ?? new Set()).map((f) => ({ ...f, ok: null })) : [];
    }
    let stands = false;
    for (const f of st.forward) {
      if (f.ok === false) {
        continue;
      }
      if (f.ok === null) {
        if (f.hole === null) {
          this.candidates += 1;
        }
        f.ok = await this.accept(site, st, f.text);
        this.log("  " + f.what + (f.ok ? "" : ": bend2 refuses it\n      " + f.text.split("\n")[0] + "\n      "
          + (this.last_refusal ?? "").split("\n").slice(1, 3).map((l) => l.replace(/^- /, "").replace(/\s+/g, " ")).join("; ")));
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
      const s = await this.solve(cs, depth, slice, sub || st.splits.length > 0);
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
        break;
      }
    }
    if (!stands && st.problem !== null && !(st.problem instanceof Unsupported) && !st.exhausted && st.tried < slice) {
      // with nothing else to try, the search may as well take all the time
      await this.direct(site, st, info, st.problem, st.splits.length === 0 && st.simp === null && depth === 0 && !sub ? this.remaining() : slice);
      if (st.solution !== null) {
        return st.solution;
      }
    }
    // the goal rewriting left, searched as a hole of its own
    if (!stands && st.simp !== null && st.simp.ok !== false) {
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
    for (const sp of st.splits) {
      if (sp.ok === null) {
        sp.ok = await this.accept(site, st, sp.skel);
        this.log("  match on " + sp.vars.map((i) => info.bnd[i]).join(", ") + (sp.ok ? "" : ": bend2 refuses it"));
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
    st.dead = !stands && st.exhausted && st.splits.every((sp) => sp.ok === false) && (st.simp === null || st.simp.ok === false);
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
      // A statement that is false at an instance has no proof: no search.
      cex = st0.probe.ok ? refute(st0.probe.info) : null;
      if (cex !== null && st0.probe.ok) {
        // and no later hole is filled with it
        this.o.avoid.add(st0.probe.info.def);
        this.log("  " + cex);
      } else if (this.o.simp && per < 0.1) {
        this.deadline = performance.now() + Math.min(1, this.o.timeout / 8) * 1000;
        try {
          term = await this.solve(site, 0, 0);
        } catch (e) {
          if (!(e instanceof TimeUp)) {
            throw e;
          }
        } finally {
          this.deadline = start + this.o.timeout * 1000;
        }
      }
      for (let slice = Math.min(0.25, this.o.timeout); term === null && cex === null; slice *= 4) {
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
    const done = (status: Status, reason: Reason | null, message: string | null): Report => ({
      status, reason, goal, term, message,
      how: term === null ? null : term === "{==}" ? "evaluation" : this.searches === 0 ? "rewriting" : "search",
      seconds: (performance.now() - start) / 1000,
      candidates: this.candidates, searches: this.searches, steps: this.steps,
    });
    if (term !== null) {
      return done("filled", null, null);
    }
    if (st === undefined) {
      return done("not found", "timeout", "bend2 did not get to the hole within " + String(this.o.timeout) + "s");
    }
    if (!st.probe.ok) {
      return done(st.probe.status, st.probe.status === "unsupported" ? "no goal" : "unreached", st.probe.why);
    }
    if (cex !== null) {
      return done("not found", "false", cex);
    }
    // refused: bend2 took none of the terms found, not even for one case
    if (this.candidates > 0 && this.refusals === this.candidates) {
      return done("refused", "refused", this.last_refusal);
    }
    if (st.problem instanceof Unsupported && this.searches === 0) {
      return done("unsupported", "unsupported", "the goal has " + st.problem.why);
    }
    const out = timed_out || !st.dead;
    return done("not found", out ? "timeout" : "exhausted", (out ? "no term within " + String(this.o.timeout) + "s" : "no term exists in the search space")
      + (this.refusals === 0 ? "" : "; bend2 refused " + String(this.refusals) + " of the terms found, the last with:\n" + String(this.last_refusal)));
  }
}
