// Rewriting: what `simp` is to Lean's Canonical, with its proof written out.
//
// bend2 has no tactic to replay a simplification, so the rewriter here keeps
// its own proof. A goal {l == r : T} has both sides put in bend2's normal
// form and then rewritten, left to right, with the equations at hand:
//
// - the premises whose type ends in an equation (the defs above the hole, or
//   the --premise ones), their parameters as pattern variables;
// - the induction hypotheses of the hole's def, the parameters after the
//   recursive one as pattern variables;
// - the hypotheses of the context that are equations (a variable on one side
//   is replaced by the other side; else the larger side by the smaller).
//
// Every step is `Equal.cong` of the equation's instance under the context it
// was applied in, the steps of a side are chained by `Equal.trans`, and
// bend2 computes between them. If the two sides meet, that is the proof; if
// they do not, the proof is written around one hole, the equation between
// the two normal forms, which goes back to the search.
//
// An equation that only permutes its variables (commutativity) is applied
// when it brings a smaller term forward, in a fixed order of terms (by size,
// then by spelling), so it cannot loop, and it is applied after the others;
// anything else that loops runs into the bound on steps.
//
// bend2 counts uses, and a proof by rewriting passes the context's variables
// to its equations: where uses count, a step is taken only if the variables
// it consumes (the ones in its arguments for parameters that are not erased,
// the hypothesis itself, the columns of a recursive call) are still to
// spend. Nothing here is trusted: bend2 checks the proof like any other
// candidate.

import { B, type HTerm, type LTerm, type Name } from "./bend.ts";
import { sub_vars, visible, type HoleInfo } from "./holes.ts";
import { TODO } from "./holes.ts";
import type { Options } from "./problem.ts";

const PBASE = 1 << 20;      // the indices of pattern variables
const MAX_STEPS = 64;       // rewrites of one side
const MAX_RULES = 400;
const MAX_NODES = 40000;    // nodes normalized for one hole
const MAX_SIZE = 6000;      // a term's key, in characters
const MAX_DEPTH = 2000;     // a normal form, in nested constructors

class Over {}
// one term is too deep to normalize: a lemma that has it is left out, the
// rest of the rewriting goes on
class Deep extends Over {}

type Eq = { a: HTerm; b: HTerm; T: HTerm };

type Rule = {
  name: string;
  head: string;                               // the pattern's head, for indexing
  pat: HTerm;                                 // normal form of the left side
  n: number;                                  // pattern variables
  inst: (xs: HTerm[]) => Eq | null;           // the equation at an instance
  proof: (xs: LTerm[]) => LTerm;              // its proof there
  // the right side is the left one with its variables permuted: the
  // variables in the order each side first names them
  perm: { left: number[]; right: number[] } | null;
  live: boolean[];                            // the parameters that are not erased
  fixed: number[];                            // context variables every use consumes
};

type Step = { from: HTerm; to: HTerm; proof: LTerm };

// `spent`: the linear variables of the context the proof consumes
export type Simp = { text: string; hole: number | null; steps: number; spent: number[] };

function lt(t: object): LTerm {
  return t as LTerm;
}

function ht(t: object): HTerm {
  return t as HTerm;
}

const app = (f: LTerm, xs: LTerm[]): LTerm => xs.reduce((g, x) => lt({ $: "App", f: g, x }), f);

// The recursive calls of the hole's def that bend2's descent accepts, as
// problem_build finds them: the columns before the recursive one as they
// are, a strict part y of that column in its place.
export function induction_calls(info: HoleInfo): Array<{ prefix: HTerm[]; y: Extract<HTerm, { $: "Var" }> }> {
  const out: Array<{ prefix: HTerm[]; y: Extract<HTerm, { $: "Var" }> }> = [];
  const tld = info.tld;
  if (tld === null || info.cols === null || tld.u === true) {
    return out;
  }
  const cols = info.cols;
  const plain = (t: HTerm): boolean => {
    const s = B.term_strip(t);
    return s.$ === "Var" ? visible(info, s.i) : s.$ === "Ctr" && s.x.every(plain);
  };
  for (let j = 0; j < cols.length && j < info.qs.length; j++) {
    if (info.qs[j].$ === "None" || !cols.slice(0, j).every(plain)) {
      continue;
    }
    for (const y of sub_vars(cols[j])) {
      const ann = info.vars.find((v) => v[0] === y.i);
      if (!visible(info, y.i) || ann === undefined) {
        continue;
      }
      try {
        const prefix = cols.slice(0, j);
        const dom = B.tele_head(info.book, B.tele_fill(info.book, tld.T, prefix, info.ctx), info.ctx).A;
        if (B.term_compare("LE", info.book, ann[1].T, dom, info.bnd.length)) {
          out.push({ prefix, y });
        }
      } catch {
        // no hypothesis on y
      }
    }
  }
  return out;
}

// The defs a hole's search may use by the options alone: the ones asked
// for, and without --only-premises the defs of the file and its imports.
export function premise_defs(info: HoleInfo, opts: Options): Name[] {
  const book = info.book;
  const out = new Set<Name>();
  if (!opts.only_premises) {
    for (const k of Object.keys(book.tlds)) {
      const t = book.tlds[k];
      if (t.$ === "Def" && t.b !== true && t.v !== null && t.x === 0 && !k.includes("~")) {
        out.add(k);
      }
    }
  }
  for (const p of opts.premises) {
    for (const k of Object.keys(book.tlds)) {
      if (book.tlds[k].$ === "Def" && (k === p || B.name_show(info.file, k) === p || B.name_key(k) === p)) {
        out.add(k);
        break;
      }
    }
  }
  out.delete(info.def);
  for (const k of opts.avoid) {
    out.delete(k);
  }
  return [...out].filter((k) => {
    const t = book.tlds[k];
    return t.$ === "Def" && t.u !== true && t.x === 0 && (t.v !== null || t.b === true);
  });
}

class Rewriter {
  private readonly book: HoleInfo["book"];
  private readonly d: number;
  private fuel = MAX_NODES;
  private readonly rules = new Map<string, Rule[]>();
  private count = 0;

  // uses of the context's variables so far, where they count
  private readonly spent = new Map<number, number>();
  private readonly quant = new Map<number, string>();

  constructor(private readonly info: HoleInfo, private readonly taken: Set<string>, private readonly counted: boolean, gone: Set<number>) {
    this.book = info.book;
    this.d = info.bnd.length;
    for (const [i, a] of info.vars) {
      this.quant.set(i, a.q.$);
    }
    // what the term around the hole consumed already
    for (const i of gone) {
      this.spent.set(i, 1);
    }
  }

  // the context variables of `t`
  vars(t0: HTerm, out: number[]): void {
    const t = B.term_strip(t0);
    if (t.$ === "Var") {
      if (t.i >= 0 && t.i < this.d) {
        out.push(t.i);
      }
    } else if (t.$ === "App") {
      this.vars(t.f, out);
      this.vars(t.x, out);
    } else if (t.$ === "Ctr") {
      t.x.forEach((x) => this.vars(x, out));
    } else if (t.$ !== "Ref" && t.$ !== "Lit") {
      for (const m of this.key(t).matchAll(/"\$":"Var","k":"(?:[^"\\]|\\.)*","i":(\d+)/g)) {
        if (Number(m[1]) < this.d) {
          out.push(Number(m[1]));
        }
      }
    }
  }

  // Whether the uses fit what is left of each variable; if so they are spent.
  private spend(uses: number[]): boolean {
    if (!this.counted) {
      return true;
    }
    const more = new Map<number, number>();
    for (const i of uses) {
      more.set(i, (more.get(i) ?? 0) + 1);
    }
    for (const [i, n] of more) {
      const q = this.quant.get(i);
      if (q === "Many") {
        continue;
      }
      if (q !== "Lone" || (this.spent.get(i) ?? 0) + n > 1) {
        return false;
      }
    }
    for (const [i, n] of more) {
      this.spent.set(i, (this.spent.get(i) ?? 0) + n);
    }
    return true;
  }

  // bend2's normal form, outside binders
  // (not past MAX_DEPTH constructors deep: a number computed in successors,
  // 2^32 by Nat.pow, is a chain whose every link holds the rest of the
  // computation, and memory goes long before the fuel does)
  nf(t: HTerm, depth: number = 0): HTerm {
    if (--this.fuel < 0) {
      throw new Over();
    }
    if (depth > MAX_DEPTH) {
      throw new Deep();
    }
    const tm = B.term_force(B.term_wnf(this.book, t));
    switch (tm.$) {
      case "App": return ht({ $: "App", f: tm.f.$ === "Ref" ? tm.f : this.nf(tm.f, depth + 1), x: this.nf(tm.x, depth + 1) });
      case "Ctr": return ht({ $: "Ctr", k: tm.k, x: tm.x.map((x) => this.nf(x, depth + 1)) });
      default: return tm;
    }
  }

  key(t: HTerm): string {
    const k = B.term_key(B.term_lower(t, this.d));
    if (k.length > MAX_SIZE * 8) {
      throw new Over();
    }
    return k;
  }

  private peel(t: HTerm): HTerm {
    if (t.$ === "Lit" && t.k === "Nat" && this.book.ctrs["Succ"]?.f === "Nat") {
      return t.v === 0 ? ht({ $: "Ctr", k: "Zero", x: [] }) : ht({ $: "Ctr", k: "Succ", x: [ht({ $: "Lit", k: "Nat", v: t.v - 1 })] });
    }
    return t;
  }

  // `p` with its pattern variables in `s` is `t`
  private match(p0: HTerm, t0: HTerm, s: Map<number, HTerm>): boolean {
    let p = B.term_strip(p0);
    let t = B.term_strip(t0);
    if (p.$ === "Var" && p.i >= PBASE) {
      const had = s.get(p.i);
      if (had === undefined) {
        s.set(p.i, t);
        return true;
      }
      return this.key(had) === this.key(t);
    }
    if (p.$ === "Lit" && t.$ === "Ctr") {
      p = this.peel(p);
    } else if (p.$ === "Ctr" && t.$ === "Lit") {
      t = this.peel(t);
    }
    if (p.$ !== t.$) {
      return false;
    }
    switch (p.$) {
      case "Var": return p.i === (t as typeof p).i;
      case "Ref": return p.k === (t as typeof p).k;
      case "Lit": return p.k === (t as typeof p).k && p.v === (t as typeof p).v;
      case "App": return this.match(p.f, (t as typeof p).f, s) && this.match(p.x, (t as typeof p).x, s);
      case "Ctr": {
        const u = t as typeof p;
        return p.k === u.k && p.x.length === u.x.length && p.x.every((x, j) => this.match(x, u.x[j], s));
      }
      default: return this.key(p) === this.key(t);
    }
  }

  // `q` is `p` with its pattern variables renamed one to one
  private variant(p0: HTerm, q0: HTerm, m: Map<number, number>): boolean {
    const p = B.term_strip(p0);
    const q = B.term_strip(q0);
    if (p.$ === "Var" && p.i >= PBASE) {
      if (q.$ !== "Var" || q.i < PBASE) {
        return false;
      }
      const had = m.get(p.i);
      if (had === undefined) {
        if ([...m.values()].includes(q.i)) {
          return false;
        }
        m.set(p.i, q.i);
        return true;
      }
      return had === q.i;
    }
    if (p.$ !== q.$) {
      return false;
    }
    switch (p.$) {
      case "App": return this.variant(p.f, (q as typeof p).f, m) && this.variant(p.x, (q as typeof p).x, m);
      case "Ctr": {
        const u = q as typeof p;
        return p.k === u.k && p.x.length === u.x.length && p.x.every((x, j) => this.variant(x, u.x[j], m));
      }
      default: return this.key(p) === this.key(q);
    }
  }

  // the pattern variables of `t`, in the order it first names them
  private pvars(t0: HTerm, out: Set<number>): void {
    const t = B.term_strip(t0);
    if (t.$ === "Var" && t.i >= PBASE) {
      out.add(t.i);
    } else if (t.$ === "App") {
      this.pvars(t.f, out);
      this.pvars(t.x, out);
    } else if (t.$ === "Ctr") {
      t.x.forEach((x) => this.pvars(x, out));
    }
  }

  private occurs(i: number, t0: HTerm): boolean {
    const t = B.term_strip(t0);
    return t.$ === "Var" ? t.i === i : t.$ === "App" ? this.occurs(i, t.f) || this.occurs(i, t.x)
      : t.$ === "Ctr" ? t.x.some((x) => this.occurs(i, x)) : this.key(t).includes("\"i\":" + String(i) + ",");
  }

  private head(t: HTerm): string {
    const h = B.term_strip(B.term_unapply(B.term_strip(t))[0]);
    return h.$ === "Ref" ? "r:" + h.k : h.$ === "Var" ? "v:" + String(h.i) : h.$ === "Ctr" ? "c:" + h.k : h.$;
  }

  private eql(t: HTerm): Eq | null {
    const w = B.term_force(B.term_wnf(this.book, t));
    return w.$ === "Eql" ? { a: w.a, b: w.b, T: w.T } : null;
  }

  private add(r: Rule): void {
    if (this.count >= MAX_RULES) {
      return;
    }
    this.count += 1;
    const at = this.rules.get(r.head);
    if (at === undefined) {
      this.rules.set(r.head, [r]);
    } else {
      at.push(r);
    }
  }

  // An equation under a telescope: `name` applied to `given`, then to the
  // parameters left, which the left side must determine.
  telescope(name: string, tel: HTerm, proof: (xs: LTerm[]) => LTerm, fixed: number[] = []): void {
    try {
      const doms = B.tele_unbind(this.book, tel).doms;
      const n = doms.length;
      const xs = Array.from({ length: n }, (_, j) => B.Var<HTerm>("?" + String(j), PBASE + j) as HTerm);
      const inst = (ys: HTerm[]): Eq | null => this.eql(B.tele_fill(this.book, tel, ys, this.info.ctx));
      const eq = inst(xs);
      if (eq === null) {
        return;
      }
      const pat = this.nf(eq.a);
      const head = this.head(pat);
      const seen = new Set<number>();
      this.pvars(pat, seen);
      // a left side that computes away, or leaves a parameter open, is no rule
      if (!head.startsWith("r:") || seen.size !== n) {
        return;
      }
      const rhs = this.nf(eq.b);
      const right = new Set<number>();
      this.pvars(rhs, right);
      const perm = this.variant(pat, rhs, new Map()) ? { left: [...seen], right: [...right] } : null;
      this.add({ name, head, pat, n, inst, proof, perm, live: doms.map((x) => x[0].$ !== "None"), fixed });
    } catch (e) {
      if (e instanceof Over && !(e instanceof Deep)) {
        throw e;
      }
      // a type bend2 does not evaluate here, or a side too deep: no rule
    }
  }

  // A hypothesis that is an equation.
  // the variables a hypothesis replaces, each with the ones its replacement names
  private readonly replaced = new Map<number, number[]>();

  hypothesis(i: number, k: Name, T: HTerm): void {
    let eq: Eq | null;
    try {
      eq = this.eql(T);
    } catch {
      return;
    }
    if (eq === null) {
      return;
    }
    const { a, b, T: A } = eq;
    const na = this.nf(a);
    const nb = this.nf(b);
    const h = lt({ $: "Var", k, i });
    const va = B.term_strip(na);
    const vb = B.term_strip(nb);
    let flip = false;
    // a variable is replaced by the other side unless that leads back to it
    // through the variables already replaced (y by add(x, f), then x by
    // add(y, g), would never end)
    const free = (x: number, t: HTerm): boolean => {
      const vs: number[] = [];
      this.vars(t, vs);
      const seen = new Set<number>();
      for (let v = vs.pop(); v !== undefined; v = vs.pop()) {
        if (v === x) {
          return false;
        }
        if (!seen.has(v)) {
          seen.add(v);
          vs.push(...(this.replaced.get(v) ?? []));
        }
      }
      return true;
    };
    const replace = (x: number, t: HTerm): void => {
      const vs: number[] = [];
      this.vars(t, vs);
      this.replaced.set(x, vs);
    };
    if (va.$ === "Var" && free(va.i, nb)) {
      flip = false;
      replace(va.i, nb);
    } else if (vb.$ === "Var" && free(vb.i, na)) {
      flip = true;
      replace(vb.i, na);
    } else if (va.$ === "Var" || vb.$ === "Var") {
      return;
    } else {
      flip = this.key(na).length < this.key(nb).length;
    }
    const lower = (x: HTerm): LTerm => B.term_lower(x, this.d);
    const pat = flip ? nb : na;
    if (this.key(na) === this.key(nb)) {
      return;
    }
    this.add({
      name: k, head: this.head(pat), pat, n: 0, perm: null, live: [], fixed: [i],
      inst: () => (flip ? { a: b, b: a, T: A } : { a, b, T: A }),
      proof: () => (flip ? app(lt({ $: "Ref", k: "Equal.sym" }), [lower(A), lower(a), lower(b), h]) : h),
    });
  }

  get size(): number {
    return this.count;
  }

  get consumed(): number[] {
    return [...this.spent.keys()];
  }

  private fresh(): string {
    let name = "x";
    for (let n = 1; this.info.bnd.includes(name) || this.taken.has(name); n++) {
      name = "x" + String(n);
    }
    return name;
  }

  // the order of terms: by size, then by spelling
  private before(a: HTerm, b: HTerm): boolean {
    const ka = this.key(a);
    const kb = this.key(b);
    return ka.length !== kb.length ? ka.length < kb.length : ka < kb;
  }

  // One rewrite somewhere in `t` (a normal form), innermost first, by an
  // equation that permutes (`perm`) or by one that does not.
  private step(t: HTerm, T: HTerm, seen: Set<string>, perm: boolean): Step | null {
    const x = this.fresh();
    const lower = (u: HTerm): LTerm => B.term_lower(u, this.d);
    const at = (sub: HTerm, wrap: ((u: HTerm) => HTerm) | null): Step | null => {
      const s0 = B.term_strip(sub);
      // the parts first
      if (s0.$ === "App") {
        const [h, args] = B.term_unapply(s0);
        for (let j = 0; j < args.length; j++) {
          const w = (u: HTerm): HTerm => {
            const whole = args.map((a, i) => (i === j ? u : a)).reduce((f, a) => ht({ $: "App", f, x: a }), h);
            return wrap === null ? whole : wrap(whole);
          };
          const r = at(args[j], w);
          if (r !== null) {
            return r;
          }
        }
      } else if (s0.$ === "Ctr") {
        for (let j = 0; j < s0.x.length; j++) {
          const w = (u: HTerm): HTerm => {
            const whole = ht({ $: "Ctr", k: s0.k, x: s0.x.map((a, i) => (i === j ? u : a)) });
            return wrap === null ? whole : wrap(whole);
          };
          const r = at(s0.x[j], w);
          if (r !== null) {
            return r;
          }
        }
      }
      for (const rule of this.rules.get(this.head(s0)) ?? []) {
        if ((rule.perm !== null) !== perm) {
          continue;
        }
        const s = new Map<number, HTerm>();
        if (!this.match(rule.pat, s0, s)) {
          continue;
        }
        const xs = Array.from({ length: rule.n }, (_, j) => s.get(PBASE + j) as HTerm);
        if (rule.perm !== null) {
          // only if the right side names a smaller term first
          const { left, right } = rule.perm;
          let j = 0;
          while (j < left.length && left[j] === right[j]) {
            j += 1;
          }
          if (j === left.length || !this.before(s.get(right[j]) as HTerm, s.get(left[j]) as HTerm)) {
            continue;
          }
        }
        let eq: Eq | null;
        try {
          eq = rule.inst(xs);
        } catch {
          continue;
        }
        if (eq === null) {
          continue;
        }
        const rhs = this.nf(eq.b);
        const to = this.nf(wrap === null ? rhs : wrap(rhs));
        const k = this.key(to);
        if (seen.has(k) || k.length > MAX_SIZE) {
          continue;
        }
        const uses = rule.fixed.slice();
        xs.forEach((u, j) => {
          if (rule.live[j]) {
            this.vars(u, uses);
          }
        });
        if (!this.spend(uses)) {
          continue;
        }
        seen.add(k);
        const e = rule.proof(xs.map(lower));
        const proof = wrap === null ? e : app(lt({ $: "Ref", k: "Equal.cong" }), [
          lower(eq.T), lower(T),
          lt({ $: "Lam", k: x, i: this.d, f: B.term_lower(wrap(B.Var<HTerm>(x, this.d) as HTerm), this.d + 1) }),
          lower(s0), lower(rhs), e,
        ]);
        return { from: t, to, proof };
      }
      return null;
    };
    return at(t, null);
  }

  // `t` rewritten as far as it goes.
  side(t0: HTerm, T: HTerm): { t: HTerm; steps: Step[] } {
    let t = this.nf(t0);
    const seen = new Set<string>([this.key(t)]);
    const steps: Step[] = [];
    while (steps.length < MAX_STEPS) {
      const s = this.step(t, T, seen, false) ?? this.step(t, T, seen, true);
      if (s === null) {
        break;
      }
      steps.push(s);
      t = s.to;
    }
    return { t, steps };
  }

  // the proof of {from == to} that the steps make
  chain(steps: Step[], T: HTerm): LTerm {
    const lower = (u: HTerm): LTerm => B.term_lower(u, this.d);
    const end = lower(steps[steps.length - 1].to);
    const A = lower(T);
    let out = steps[steps.length - 1].proof;
    for (let i = steps.length - 2; i >= 0; i--) {
      out = app(lt({ $: "Ref", k: "Equal.trans" }), [A, lower(steps[i].from), lower(steps[i].to), end, steps[i].proof, out]);
    }
    return out;
  }
}

// The goal of the hole, rewritten: a proof, or a proof around one hole, or
// null when nothing rewrites (or the goal is no equation, or the terms grow
// past the bounds). `live`: uses count at the hole.
export function simp_goal(info: HoleInfo, opts: Options, live: boolean, taken: Set<string>, stmt: boolean, gone: Set<number> = new Set()): Simp | null {
  const book = info.book;
  if (book.tlds["Equal.cong"]?.$ !== "Def" || book.tlds["Equal.trans"]?.$ !== "Def" || book.tlds["Equal.sym"]?.$ !== "Def") {
    return null;
  }
  const d = info.bnd.length;
  const rw = new Rewriter(info, taken, live, gone);
  try {
    const goal = B.term_force(B.term_wnf(book, info.goal));
    if (goal.$ !== "Eql") {
      return null;
    }
    // hypotheses, induction hypotheses, premises: in that order of choice
    for (const [i, a] of info.vars) {
      if (visible(info, i)) {
        rw.hypothesis(i, a.k, a.T);
      }
    }
    const tld = info.tld;
    if (tld !== null) {
      for (const { prefix, y } of induction_calls(info)) {
        const given = prefix.concat([y]);
        const pre = given.map((c) => B.term_lower(c, d));
        // the call consumes the variables of its columns that are not erased
        const fixed: number[] = [];
        given.forEach((c, j) => {
          if (info.qs[j]?.$ !== "None") {
            rw.vars(c, fixed);
          }
        });
        rw.telescope(info.def, B.tele_fill(book, tld.T, given, info.ctx), (xs) => app(lt({ $: "Ref", k: info.def }), pre.concat(xs)), fixed);
      }
    }
    for (const k of premise_defs(info, opts)) {
      rw.telescope(k, (book.tlds[k] as { T: HTerm }).T, (xs) => app(lt({ $: "Ref", k }), xs));
    }
    if (rw.size === 0) {
      return null;
    }
    const L = rw.side(goal.a, goal.T);
    const R = rw.side(goal.b, goal.T);
    const n = L.steps.length + R.steps.length;
    if (n === 0) {
      return null;
    }
    const lower = (u: HTerm): LTerm => B.term_lower(u, d);
    const A = lower(goal.T);
    const ref = (k: string, xs: LTerm[]): LTerm => app(lt({ $: "Ref", k }), xs);
    const l0 = lower(rw.nf(goal.a));
    const r0 = lower(rw.nf(goal.b));
    const ln = lower(L.t);
    const rm = lower(R.t);
    const meet = B.term_compare("EQ", book, L.t, R.t, d);
    // from the right side's normal form back to the right side
    const back = R.steps.length === 0 ? null : ref("Equal.sym", [A, r0, rm, rw.chain(R.steps, goal.T)]);
    let top: LTerm;
    if (meet) {
      top = L.steps.length === 0 ? (back as LTerm) : back === null ? rw.chain(L.steps, goal.T)
        : ref("Equal.trans", [A, l0, ln, r0, rw.chain(L.steps, goal.T), back]);
    } else {
      top = lt({ $: "Hol", k: TODO.slice(1) });
      if (back !== null) {
        top = ref("Equal.trans", [A, ln, rm, r0, top, back]);
      }
      if (L.steps.length > 0) {
        top = ref("Equal.trans", [A, l0, ln, r0, rw.chain(L.steps, goal.T), top]);
      }
    }
    const text = B.term_show(top, stmt ? -1 : 2, info.bnd.slice(), info.file);
    const bare = text.replace(/"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)+'/g, '""');
    const holes = bare.split(TODO).length - 1;
    if (/\^|\w~|~\d/.test(bare) || holes !== (meet ? 0 : 1) || text.split(TODO).length - 1 !== holes || /\?(?!TODO\b)/.test(bare)) {
      return null;
    }
    return { text, hole: meet ? null : text.indexOf(TODO), steps: n, spent: rw.consumed };
  } catch (e) {
    // too large, too deep, or a term bend2 does not evaluate: no rewriting
    if (e instanceof Over || e instanceof RangeError || (typeof e === "object" && e !== null && (e as { $?: string }).$ === "Err")) {
      return null;
    }
    throw e;
  }
}
