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

import { B, type Book, type HTerm } from "./bend.ts";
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
    const l = B.term_snf(book, A.a);
    const r = B.term_snf(book, A.b);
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

// a closed term made of constructors and literals alone (no floats: a NaN
// is not equal to itself)
function value(t0: HTerm): boolean {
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
      const l = B.term_snf(book, R.a);
      const r = B.term_snf(book, R.b);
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
    return go(def.T, []);
  } catch (e) {
    // a term bend2 cannot evaluate or print
    if (e instanceof RangeError || (typeof e === "object" && e !== null && (e as { $?: string }).$ === "Err")) {
      return null;
    }
    throw e;
  }
}
