// Forward steps: what Lean's front end does to a goal's hypotheses before
// Canonical sees it (destruct), and what Lean's simp set does to an equation
// between constructors (they differ: it is False; they agree: their fields
// are equal), written as Bend statements in front of the hole. bend2 has no
// tactic for any of it, but it has J (`%e : P; body`), a pattern on the left
// of `=`, and a lambda-match that can stand in a motive, and those are
// enough:
//
// - clash: e : {C{..} == D{..} : T} closes any goal. The motive is Unit at C
//   and Empty at D, so `%e : motive; Unit{}` is a value of Empty.
// - destruct: a hypothesis of a datatype with one constructor is opened into
//   its fields (`(c, p) = h`), and so is a recursive call whose result is
//   one (by a lambda-match applied to the call): Canonical has no
//   projections to reach them with.
// - injectivity: e : {C{a..} == C{b..} : T} gives {a == b} field by field,
//   by J with the field's projection in the motive.
// - substitution: e : {x == t} with x a variable rewrites a goal that is not
//   an equation (those go through simp.ts) to speak of t.
//
// Each step is one candidate; the solver takes the first that bend2 accepts
// and goes on at the hole it leaves, where the next step is found from what
// bend2 says of that hole. A statement closes the def's parameters for
// `match`, so a step is an alternative to the case splits, not a
// preparation for them.

import { B, type HTerm, type LTerm, type Name } from "./bend.ts";
import { TODO, visible, type HoleInfo } from "./holes.ts";
import { induction_calls } from "./simp.ts";

// `tag`: what the step was made from, so that it is not taken twice on the
// way to one hole. `hole`: where the ?TODO is in `text`, or null when it
// closes the goal. `spent`: the hypotheses the step consumes; one that is
// linear is gone for whatever fills the hole.
export type Forward = { tag: string; what: string; text: string; hole: number | null; spent: string[] };

// A recursive call whose result is of a datatype with several constructors,
// taken apart by a lambda-match with one hole in each arm: the case split
// Lean's Canonical makes with the type's recursor.
export type Cases = { what: string; text: string; holes: number[]; spent: string[] };

// whether a lowered term names a variable of index `from` up to `to`
export function mentions(t: unknown, from: number, to: number): boolean {
  if (typeof t !== "object" || t === null) {
    return false;
  }
  const o = t as Record<string, unknown>;
  if (o.$ === "Var" && typeof o.i === "number") {
    return o.i >= from && o.i < to;
  }
  return Object.keys(o).some((k) => k !== "s" && mentions(o[k], from, to));
}

// the lowered term with the variable of index `i` named `k`
function rename(t: unknown, i: number, k: string): unknown {
  if (Array.isArray(t)) {
    return t.map((x) => rename(x, i, k));
  }
  if (typeof t !== "object" || t === null) {
    return t;
  }
  const o = t as Record<string, unknown>;
  if (o.$ === "Var" && o.i === i) {
    return { ...o, k };
  }
  const out: Record<string, unknown> = {};
  for (const key of Object.keys(o)) {
    out[key] = key === "s" ? o[key] : rename(o[key], i, k);
  }
  return out;
}

const STEPS = 8;
const SIZE = 400;

export function forward_steps(info: HoleInfo, taken: Set<string>, ind: number, done: Set<string>, spent: Set<string>, cases: Cases[] = []): Forward[] {
  const book = info.book;
  const ctx = info.ctx;
  const n = info.bnd.length;
  const out: Forward[] = [];
  // so many steps on the way to one hole are enough
  if (done.size >= STEPS) {
    return out;
  }
  const pad = "\n" + " ".repeat(ind);
  const whnf = (t: HTerm): HTerm => {
    let x = B.term_force(B.term_wnf(book, t));
    while (x.$ === "Lit" && x.k === "Nat") {
      x = B.term_force(B.lit_step(x));
    }
    return x;
  };
  // (a term past SIZE applications is not printed, and the step that needs
  // it is not taken: what is left of a number computed in successors, the
  // predecessor of Nat.pow(2n, 32n), is a tree that doubles with every level)
  const show = (t: HTerm, top: number, bnd: Name[] = info.bnd): string => {
    let left = SIZE;
    const walk = (x0: HTerm): void => {
      if (--left < 0) {
        throw new RangeError("a term too large to print");
      }
      const x = B.term_force(x0);
      if (x.$ === "App") {
        walk(x.f);
        walk(x.x);
      } else if (x.$ === "Ctr") {
        x.x.forEach(walk);
      }
    };
    walk(t);
    return B.term_show(B.term_lower(t, n), top, bnd.slice(), info.file);
  };
  const used = new Set<string>();
  const fresh = (base: string): string => {
    const b = /^[A-Za-z][A-Za-z0-9_]*$/.test(base) ? base : "x";
    let name = b;
    for (let k = 1; info.bnd.includes(name) || taken.has(name) || used.has(name); k++) {
      name = b + String(k);
    }
    used.add(name);
    return name;
  };
  const guard = (f: () => void): void => {
    used.clear();
    try {
      f();
    } catch (e) {
      // a type bend2 cannot evaluate or print: no step from it
      if (!(e instanceof RangeError) && !(typeof e === "object" && e !== null && (e as { $?: string }).$ === "Err")) {
        throw e;
      }
    }
  };
  // the constructor of a one-constructor datatype, and names for its fields
  const fields = (A: Extract<HTerm, { $: "ADT" }>): { ctr: { k: Name; f: Name }; names: string[] } | null => {
    const cs = B.book_adt(book, A, ctx).c;
    if (cs.length !== 1 || cs[0].n === 0) {
      return null;
    }
    const ctr = cs[0];
    const names: string[] = [];
    let tel = B.tele_fill(book, ctr.T, A.x, ctx);
    for (let j = 0; j < ctr.n; j++) {
      const all = B.tele_head(book, tel, ctx);
      // a field of the datatype itself (a word's tail): opening it leads to
      // opening that, with no end
      const F = whnf(all.A);
      if (F.$ === "ADT" && F.k === A.k) {
        return null;
      }
      names.push(fresh(/^[A-Za-z]/.test(all.k) ? all.k[0] : "x"));
      tel = all.B(B.Var(all.k, n + j));
    }
    return { ctr, names };
  };
  // the pattern that opens a value of it
  const pattern = (A: Extract<HTerm, { $: "ADT" }>): string | null => {
    const fs = fields(A);
    return fs === null ? null
      : fs.ctr.f === "Sigma" && fs.ctr.k === "Tuple" && fs.names.length === 2 ? "(" + fs.names.join(", ") + ")"
      : B.name_show(info.file, fs.ctr.k) + "{" + fs.names.join(", ") + "}";
  };

  // the variables a term passed as an argument names
  const names = (t: HTerm): string[] => {
    const x = B.term_strip(t);
    return x.$ === "Var" ? [x.k] : x.$ === "Ctr" ? x.x.flatMap(names) : [];
  };

  const hyps = info.vars.filter(([i, a]) => visible(info, i) && a.q.$ !== "None" && !(a.q.$ === "Lone" && spent.has(a.k)));
  const eqs: Array<{ k: string; i: number; T: Extract<HTerm, { $: "Eql" }> }> = [];
  for (const [i, a] of hyps) {
    guard(() => {
      const T = whnf(a.T);
      if (T.$ === "Eql") {
        eqs.push({ k: a.k, i, T });
      }
    });
  }

  // clash
  for (const e of eqs) {
    guard(() => {
      const l = whnf(e.T.a);
      const r = whnf(e.T.b);
      const A = whnf(e.T.T);
      if (l.$ !== "Ctr" || r.$ !== "Ctr" || l.k === r.k || A.$ !== "ADT") {
        return;
      }
      const arms = B.book_adt(book, A, ctx).c.map((c) =>
        B.name_show(info.file, c.k) + ": " + "x => ".repeat(c.n) + (c.k === l.k ? "Unit" : "Empty"));
      const motive = "{\\{" + arms.join("; ") + "} : " + show(e.T.T, 1) + " -> Type}(_)";
      const G = whnf(info.goal);
      const text = G.$ === "ADT" && G.k === "Empty" ? "%" + e.k + " : " + motive + pad + "Unit{}"
        : "Empty.absurd(" + show(info.goal, 0) + ", %" + e.k + " : " + motive + "; Unit{})";
      out.push({ tag: "clash:" + e.k, what: e.k + " equates two constructors", text, hole: null, spent: [e.k] });
    });
  }

  // destruct, a hypothesis
  for (const [, a] of hyps) {
    guard(() => {
      const tag = "destruct:" + a.k;
      const A = whnf(a.T);
      const pat = done.has(tag) || A.$ !== "ADT" ? null : pattern(A);
      if (pat !== null) {
        const text = pat + " = " + a.k + pad;
        out.push({ tag, what: "open " + a.k, text: text + TODO, hole: text.length, spent: [a.k] });
      }
    });
  }

  // injectivity
  for (const e of eqs) {
    guard(() => {
      const l = whnf(e.T.a);
      const r = whnf(e.T.b);
      const A = whnf(e.T.T);
      if (l.$ !== "Ctr" || r.$ !== "Ctr" || l.k !== r.k || A.$ !== "ADT") {
        return;
      }
      const cs = B.book_adt(book, A, ctx).c;
      const ctr = cs.find((c) => c.k === l.k);
      if (ctr === undefined || ctr.n !== l.x.length || ctr.n !== r.x.length) {
        return;
      }
      let tel = B.tele_fill(book, ctr.T, A.x, ctx);
      for (let j = 0; j < ctr.n; j++) {
        const all = B.tele_head(book, tel, ctx);
        const tag = "inj:" + e.k + ":" + String(j);
        // a field whose type speaks of the fields before it has no equation
        // of its own
        if (!done.has(tag) && !mentions(B.term_lower(all.A, n + j), n, n + j) && !B.term_compare("EQ", book, l.x[j], r.x[j], n)) {
          const a = show(l.x[j], 1);
          const F = show(all.A, 1);
          const arms = cs.map((c) => {
            const xs = Array.from({ length: c.n }, () => fresh("x"));
            return B.name_show(info.file, c.k) + ": " + xs.map((x) => x + " => ").join("") + (c.k === ctr.k ? xs[j] : a);
          });
          const proj = "{\\{" + arms.join("; ") + "} : " + show(e.T.T, 1) + " -> " + F + "}(_)";
          const name = fresh(e.k);
          const text = name + " : {" + a + " == " + show(r.x[j], 1) + " : " + F + "} = %" + e.k + " : {" + a + " == " + proj + " : " + F + "}; {==}" + pad;
          out.push({ tag, what: "the fields of " + e.k, text: text + TODO, hole: text.length, spent: [e.k] });
          return;
        }
        tel = all.B(l.x[j]);
      }
    });
  }

  // substitution, in a goal that is not an equation
  guard(() => {
    if (whnf(info.goal).$ === "Eql") {
      return;
    }
    const goal = B.term_lower(info.goal, n);
    for (const e of eqs) {
      const tag = "subst:" + e.k;
      const l = B.term_strip(B.term_force(e.T.a));
      const r = B.term_strip(B.term_force(e.T.b));
      const sides: Array<[HTerm, HTerm, boolean]> = [[r, l, false], [l, r, true]];
      for (const [x, t, sym] of sides) {
        if (done.has(tag) || x.$ !== "Var" || x.i >= n || !mentions(goal, x.i, x.i + 1) || mentions(B.term_lower(t, n), x.i, x.i + 1)) {
          continue;
        }
        const bnd = info.bnd.slice();
        bnd[x.i] = "_";
        const eq = sym ? "Equal.sym(" + [show(e.T.T, 0), show(x, 0), show(t, 0), e.k].join(", ") + ")" : e.k;
        const text = "%" + eq + " : " + B.term_show(rename(goal, x.i, "_") as LTerm, 1, bnd, info.file) + pad;
        out.push({ tag, what: "rewrite the goal with " + e.k, text: text + TODO, hole: text.length, spent: [e.k] });
        break;
      }
    }
  });

  // destruct, a recursive call
  const tld = info.tld;
  // a datatype that states something: an equation in a field of one of its
  // constructors, or of a field's (a sum of pairs of a number and an
  // equation). The result of a function, a Bool or a list, is not taken
  // apart here: that is the program's own match to write.
  const states = (A: HTerm, deep: number): boolean => {
    const W = whnf(A);
    if (W.$ === "Eql") {
      return true;
    }
    if (W.$ !== "ADT" || deep === 0) {
      return false;
    }
    return B.book_adt(book, W, ctx).c.some((ctr) => {
      let tel = B.tele_fill(book, ctr.T, W.x, ctx);
      for (let j = 0; j < ctr.n; j++) {
        const all = B.tele_head(book, tel, ctx);
        if (states(all.A, deep - 1)) {
          return true;
        }
        tel = all.B(B.Var(all.k, n + j));
      }
      return false;
    });
  };
  // the call's remaining arguments, from the variables in scope
  const complete = (args: HTerm[], T: HTerm, left: number): HTerm[][] => {
    const all = B.tele_open(book, T);
    if (all === null) {
      return [args];
    }
    const more: HTerm[][] = [];
    for (const [i, a] of left === 0 ? [] : info.vars) {
      if (more.length < 4 && visible(info, i) && B.term_compare("LE", book, a.T, all.A, n)) {
        const v: HTerm = B.Var(a.k, i);
        more.push(...complete(args.concat([v]), all.B(v), left - 1));
      }
    }
    return more.slice(0, 4);
  };
  if (tld !== null) {
    for (const ih of induction_calls(info)) {
      guard(() => {
        const first = ih.prefix.concat([ih.y]);
        for (const args of complete(first, B.tele_fill(book, tld.T, first, ctx), 2)) {
          used.clear();
          const call = B.name_show(info.file, info.def) + "(" + args.map((x) => show(x, 0)).join(", ") + ")";
          const tag = "ih:" + call;
          const T = B.tele_fill(book, tld.T, args, ctx);
          const A = whnf(T);
          if (done.has(tag) || A.$ !== "ADT") {
            continue;
          }
          const uses = args.flatMap((x, k) => info.qs[k]?.$ === "None" ? [] : names(x));
          const tail = "} : " + show(T, 1) + " -> " + show(info.goal, 1) + "}(" + call + ")";
          const cs = B.book_adt(book, A, ctx).c;
          const fs = fields(A);
          if (fs !== null) {
            // a pattern on the left of `=` takes a parameter or a field, not
            // a call: its value goes to a lambda-match
            const head = "{\\{" + B.name_show(info.file, fs.ctr.k) + ": " + fs.names.map((x) => x + " => ").join("");
            out.push({ tag, what: "open the recursive call " + call, text: head + TODO + tail, hole: head.length, spent: uses });
          } else if (cs.length >= 2 && cs.length <= 4 && states(A, 3)) {
            let text = "{\\{";
            const holes: number[] = [];
            for (const ctr of cs) {
              used.clear();
              let tel = B.tele_fill(book, ctr.T, A.x, ctx);
              const xs: string[] = [];
              for (let j = 0; j < ctr.n; j++) {
                const all = B.tele_head(book, tel, ctx);
                xs.push(fresh(/^[A-Za-z]/.test(all.k) ? all.k[0] : "x"));
                tel = all.B(B.Var(all.k, n + j));
              }
              text += (holes.length === 0 ? "" : "; ") + B.name_show(info.file, ctr.k) + ": " + xs.map((x) => x + " => ").join("");
              holes.push(text.length);
              text += TODO;
            }
            cases.push({ what: "the cases of the recursive call " + call, text: text + tail, holes, spent: uses });
          }
        }
      });
    }
  }
  return out;
}
