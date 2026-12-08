// A false statement has no proof to find, and a search for one only ends
// when its time does. So for a hole that was not filled, the statement of
// its def is evaluated at small values of the parameters: an instance whose
// two sides come out as different values says the statement is false, and
// which instance it was.
//
// Only what bend2's evaluator decides is claimed: the parameters must be of
// datatypes (their values are enumerated, constructor by constructor) or
// equations between values (which hold at an instance or rule it out), and
// both sides of the instance must evaluate to closed constructor terms. A
// parameter of any other type (a function, a word, a type) has no values
// here, so nothing is said.

import { B, type Book, type HTerm, type LTerm } from "./bend.ts";
import type { HoleInfo } from "./holes.ts";

const DEPTH = 3;        // constructors deep: a Nat up to 2n, a list up to two elements
const EACH = 6;         // values of one type
const MOST = 400;       // instances
const MILLIS = 400;

// The closed values of the type `A` that are known, the smallest first: none
// for a type that is not a datatype or an equation between values.
function values(book: Book, A0: HTerm, depth: number): HTerm[] {
  const A = B.term_force(B.term_wnf(book, A0));
  if (A.$ === "Eql") {
    const l = norm(book, A.a);
    const r = norm(book, A.b);
    return value(l) && value(r) && B.term_compare("EQ", book, l, r, 0) ? [B.Rfl()] : [];
  }
  if (A.$ !== "ADT") {
    return [];
  }
  const ctx = B.ctx_nil();
  const out: HTerm[] = [];
  // constructors with no fields first, then by depth
  for (let d = 1; d <= depth && out.length < EACH; d++) {
    for (const ctr of B.book_adt(book, A, ctx).c) {
      const fields = (tel: HTerm, n: number, xs: HTerm[], deep: boolean): void => {
        if (out.length >= EACH) {
          return;
        }
        if (n === 0) {
          // a value of exactly this depth: the shallower ones are in already
          if (deep || d === 1) {
            out.push(B.Ctr(ctr.k, xs));
          }
          return;
        }
        if (d === 1) {
          return;
        }
        const all = B.tele_head(book, tel, ctx);
        const vs = values(book, all.A, d - 1);
        const shallow = d === 2 ? [] : values(book, all.A, d - 2);
        for (let i = 0; i < vs.length; i++) {
          fields(all.B(vs[i]), n - 1, xs.concat([vs[i]]), deep || i >= shallow.length);
        }
      };
      fields(B.tele_fill(book, ctr.T, A.x, ctx), ctr.n, [], false);
    }
  }
  return out;
}

// bend2's normal form of a term down its constructors, or null past `NODES`
// of them: a number computed in successors (2^32 by Nat.pow) is a chain that
// term_snf follows until the stack ends, a gigabyte later. What is not a
// constructor or a literal is left as it is (it is not a value).
const NODES = 4000;

export function norm(book: Book, t: HTerm, left: { n: number } = { n: NODES }): HTerm | null {
  if (--left.n < 0) {
    return null;
  }
  const w = B.term_force(B.term_wnf(book, t));
  if (w.$ !== "Ctr") {
    return w;
  }
  const xs: HTerm[] = [];
  for (const x of w.x) {
    const y = norm(book, x, left);
    if (y === null) {
      return null;
    }
    xs.push(y);
  }
  return B.Ctr(w.k, xs);
}

// A number too large to count in successors, written out or behind a def
// with no parameters (2^32 as `W.two32`): arithmetic on it at an instance
// is one call of bend2's evaluator, which has no bound and does not come
// back. A statement that names one is not evaluated.
const BIG = 1 << 16;

function huge(book: Book, t: unknown, seen: Set<string> = new Set()): boolean {
  if (Array.isArray(t)) {
    return t.some((x) => huge(book, x, seen));
  }
  if (typeof t !== "object" || t === null) {
    return false;
  }
  const o = t as Record<string, unknown>;
  if (o.$ === "Lit") {
    return o.k === "Nat" && typeof o.v === "number" && o.v > BIG;
  }
  if (o.$ === "Ref" && typeof o.k === "string") {
    if (seen.has(o.k)) {
      return false;
    }
    seen.add(o.k);
    const d = book.tlds[o.k];
    if (d === undefined || d.$ !== "Def" || d.v === null || B.tele_open(book, d.T) !== null) {
      return false;
    }
    // a constant: its value, a few hundred constructors of it
    return norm(book, B.Ref(o.k), { n: 256 }) === null;
  }
  return Object.keys(o).some((k) => k !== "s" && huge(book, o[k], seen));
}

// a closed term made of constructors and literals alone (no floats: a NaN
// is not equal to itself)
function value(t0: HTerm | null): t0 is HTerm {
  if (t0 === null) {
    return false;
  }
  const t = B.term_force(t0);
  return (t.$ === "Lit" && t.k !== "F32") || (t.$ === "Ctr" && t.x.every(value));
}

// The statement of the hole's def at an instance where it is false, in
// words, or null.
export function refute(info: HoleInfo): string | null {
  const def = info.tld;
  if (def === null || def.x > 0) {
    return null;
  }
  const book = info.book;
  let end = performance.now() + MILLIS;
  let tried = 0;
  const show = (t: HTerm): string => B.term_show(B.term_lower(t, 0), -1, [], info.file);
  const go = (tel: HTerm, args: HTerm[]): string | null => {
    const all = B.tele_open(book, tel);
    if (all === null) {
      tried += 1;
      const R = B.term_force(B.term_wnf(book, tel));
      const call = B.name_show(info.file, info.def) + "(" + args.map(show).join(", ") + ")";
      if (R.$ === "ADT" && B.book_adt(book, R, B.ctx_nil()).c.length === 0) {
        return "the statement is false: " + call + " would be a value of " + show(R) + ", which has none";
      }
      if (R.$ !== "Eql") {
        return null;
      }
      const t0 = performance.now();
      const l = norm(book, R.a);
      const r = norm(book, R.b);
      // an instance that is slow to evaluate is the last: the next ones are
      // larger
      if (performance.now() - t0 > MILLIS / 4) {
        end = 0;
      }
      if (!value(l) || !value(r) || B.term_compare("EQ", book, l, r, 0)) {
        return null;
      }
      return "the statement is false: " + call + " would prove " + show(B.Eql(l, r, R.T));
    }
    for (const v of values(book, all.A, DEPTH)) {
      if (tried >= MOST || performance.now() > end) {
        return null;
      }
      const r = go(all.B(v), args.concat([v]));
      if (r !== null) {
        return r;
      }
    }
    return null;
  };
  try {
    if (huge(book, B.term_lower(def.T, 0))) {
      return null;
    }
    return go(def.T, []);
  } catch (e) {
    // a term bend2 cannot evaluate or print
    if (e instanceof RangeError || (typeof e === "object" && e !== null && (e as { $?: string }).$ === "Err")) {
      return null;
    }
    throw e;
  }
}

// The same for a hole inside a def, whose goal speaks of the variables in
// scope there (after a match, a step on a hypothesis, a lemma's use that
// leaves an equation to prove): whether the goal is false at values of
// them that their types admit. Then nothing fills the hole, and no search
// is run for it. Every variable the goal depends on, however far, must be
// of a datatype, an equation or the denial of one; a hypothesis that is any
// other function has no values here, so with one in scope nothing is said.
export function refute_goal(info: HoleInfo, millis: number = 30): boolean {
  const book = info.book;
  const n = info.bnd.length;
  const end = performance.now() + millis;
  let tried = 0;
  let over = false;
  const free = (t: unknown, out: Set<number>): void => {
    if (typeof t !== "object" || t === null) {
      return;
    }
    const o = t as Record<string, unknown>;
    if (o.$ === "Var" && typeof o.i === "number") {
      if (o.i >= 0 && o.i < n) {
        out.add(o.i);
      }
      return;
    }
    for (const k of Object.keys(o)) {
      if (k !== "s") {
        free(o[k], out);
      }
    }
  };
  const subst = (t: unknown, env: Map<number, LTerm>): unknown => {
    if (Array.isArray(t)) {
      return t.map((x) => subst(x, env));
    }
    if (typeof t !== "object" || t === null) {
      return t;
    }
    const o = t as Record<string, unknown>;
    if (o.$ === "Var" && typeof o.i === "number") {
      return env.get(o.i) ?? o;
    }
    const out: Record<string, unknown> = {};
    for (const k of Object.keys(o)) {
      out[k] = k === "s" ? o[k] : subst(o[k], env);
    }
    return out;
  };
  const at = (t: LTerm, env: Map<number, LTerm>): HTerm => B.term_higher(subst(t, env) as LTerm);
  try {
    const goal = B.term_lower(info.goal, n);
    const seen = new Set<string>();
    if (huge(book, goal, seen)) {
      return false;
    }
    const vars = info.vars.map(([i, a]) => {
      const T = B.term_lower(a.T, n);
      const names = new Set<number>();
      free(T, names);
      const W = B.term_force(B.term_wnf(book, a.T));
      return { i, T, names, plain: W.$ === "ADT" && W.x.length === 0 && names.size === 0 };
    });
    // the variables an instance must give values to: the goal's, every
    // hypothesis that is more than a plain datatype, and what they speak of
    const need = new Set<number>();
    free(goal, need);
    for (const v of vars) {
      if (!v.plain) {
        need.add(v.i);
      }
    }
    for (let grew = true; grew;) {
      grew = false;
      for (const v of vars) {
        if (need.has(v.i) || [...v.names].some((i) => need.has(i))) {
          for (const i of [v.i, ...v.names]) {
            grew = grew || !need.has(i);
            need.add(i);
          }
        }
      }
    }
    for (const v of vars) {
      // the others only have to have a value
      if (!need.has(v.i) && values(book, B.term_higher(v.T), 2).length === 0) {
        return false;
      }
    }
    const order = vars.filter((v) => need.has(v.i));
    if (order.length !== need.size || order.some((v) => huge(book, v.T, seen))) {
      return false;
    }
    const go = (j: number, env: Map<number, LTerm>): boolean => {
      if (j === order.length) {
        tried += 1;
        const G = B.term_force(B.term_wnf(book, at(goal, env)));
        if (G.$ === "ADT") {
          return B.book_adt(book, G, B.ctx_nil()).c.length === 0;
        }
        if (G.$ !== "Eql") {
          return false;
        }
        const t0 = performance.now();
        const l = norm(book, G.a);
        const r = norm(book, G.b);
        over = over || performance.now() - t0 > millis / 4;
        return value(l) && value(r) && !B.term_compare("EQ", book, l, r, 0);
      }
      const T = at(order[j].T, env);
      const W = B.term_force(B.term_wnf(book, T));
      if (W.$ === "All") {
        // the denial of an equation, {a == b} -> Empty: it holds where the
        // two sides are different values, and its proof is never looked at
        const A = B.term_force(B.term_wnf(book, W.A));
        const R = B.term_force(B.term_wnf(book, W.B(B.Rfl())));
        if (A.$ === "Eql" && R.$ === "ADT" && B.book_adt(book, R, B.ctx_nil()).c.length === 0) {
          const l = norm(book, A.a);
          const r = norm(book, A.b);
          return value(l) && value(r) && !B.term_compare("EQ", book, l, r, 0)
            && go(j + 1, new Map(env).set(order[j].i, B.term_lower(B.Rfl(), 0)));
        }
      }
      if (W.$ !== "ADT" && W.$ !== "Eql") {
        // a hypothesis with no values to enumerate: nothing is claimed
        over = true;
        return false;
      }
      for (const v of values(book, T, DEPTH)) {
        if (over || tried >= MOST || performance.now() > end) {
          over = true;
          return false;
        }
        if (go(j + 1, new Map(env).set(order[j].i, B.term_lower(v, 0)))) {
          return true;
        }
      }
      return false;
    };
    return go(0, new Map());
  } catch (e) {
    if (e instanceof RangeError || (typeof e === "object" && e !== null && (e as { $?: string }).$ === "Err")) {
      return false;
    }
    throw e;
  }
}
