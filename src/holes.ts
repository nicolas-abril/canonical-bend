// Holes: where the ?TODOs are, and what bend2 knows at one of them.
//
// The goal and the context of a hole are bend2's own: the ?TODO is renamed
// to a named hole, which bend2's checker refuses with the type it expected
// and the context it had, as terms. What the checker does not report, the
// def's left-hand side at the hole and the binders still open for a match,
// is rebuilt by walking the def's flattened body the way check-lam and
// check-mat do.

import { B, type Book, type Ctx, type CtxAnn, type Def, type File, type HTerm, type Name, type Quant, type TLD } from "./bend.ts";
import type { Checked } from "./workspace.ts";

export const TODO = "?TODO";
export const MARK = "CANONICAL_BEND_HOLE";

// The offsets of the ?TODOs of a file, outside comments and literals.
export function holes_scan(text: string): number[] {
  const out: number[] = [];
  for (let i = 0; i < text.length; i++) {
    const c = text[i];
    if (c === "#") {
      while (i < text.length && text[i] !== "\n") {
        i += 1;
      }
    } else if (c === "\"" || c === "'") {
      for (i += 1; i < text.length && text[i] !== c && text[i] !== "\n"; i++) {
        if (text[i] === "\\") {
          i += 1;
        }
      }
    } else if (c === "?" && text.startsWith(TODO, i) && !/[A-Za-z0-9_.]/.test(text[i + TODO.length] ?? "")) {
      out.push(i);
      i += TODO.length - 1;
    }
  }
  return out;
}

export function line_col(text: string, off: number): [number, number] {
  const pre = text.slice(0, off).split("\n");
  return [pre.length, pre[pre.length - 1].length + 1];
}

// the def a hole is written in, by the file's text
export function hole_def(text: string, off: number): string | null {
  let name: string | null = null;
  const re = /^(?:@unsafe\s+)?def\s+([A-Za-z_][A-Za-z0-9_.]*)/gm;
  for (let m = re.exec(text); m !== null && m.index < off; m = re.exec(text)) {
    name = m[1];
  }
  return name;
}

export type HoleInfo = {
  book: Book;         // bend2's book at the hole: the defs above it unfold
  def: Name;          // the def the hole is in
  tld: Def | null;    // that def, with its body
  goal: HTerm;
  ctx: Ctx;
  vars: Array<[number, CtxAnn]>;   // the context, by index
  bnd: Name[];        // the names in scope, by index
  file: File;         // the file's namespace and aliases, for printing
  // the def's left-hand side at the hole (its columns: a variable or a
  // constructor pattern each), with the quantities of its parameters
  cols: HTerm[] | null;
  qs: Quant[];
  // the context variables a match at the hole may scrutinize, in order
  pending: number[];
};

export type Probe =
  | { ok: true; info: HoleInfo }
  | { ok: false; status: "error" | "unsupported"; why: string };

// Reads the hole off a check of a file whose hole is ?MARK.
export function probe(checked: Checked): Probe {
  const e = checked.err;
  if (e === null) {
    return { ok: false, status: "error", why: checked.fail ?? "bend2 never checks the hole (it is not inside a def's body)" };
  }
  if (typeof e.obs !== "object" || e.obs.$ !== "Hol" || e.obs.k !== MARK) {
    return { ok: false, status: "error", why: "bend2 stops before the hole:\n" + (checked.fail ?? "") };
  }
  if (typeof e.exp === "string") {
    return { ok: false, status: "unsupported", why: "bend2 has no goal for the hole (it sits where a type is inferred: annotate it)" };
  }
  if (e.def === undefined || e.spn === undefined) {
    return { ok: false, status: "error", why: "bend2 does not say where the hole is" };
  }
  const tld = checked.tlds[e.def];
  const def = tld !== undefined && tld.$ === "Def" && tld.v !== null ? tld : null;
  const at = def === null ? null : locate(e.bok, checked.tlds, e.def, def);
  return {
    ok: true,
    info: {
      book: e.bok,
      def: e.def,
      tld: def,
      goal: e.exp,
      ctx: e.ctx,
      vars: B.pmap_to_array(e.ctx).sort((a, b) => a[0] - b[0]),
      bnd: B.ctx_scope(e.ctx),
      file: e.spn.file,
      cols: at === null ? null : at.cols,
      qs: def === null ? [] : B.tele_unbind(e.bok, def.T).doms.map((d) => d[0]),
      pending: at === null ? [] : at.pending,
    },
  };
}

type LHS = { t: HTerm; n: number };

// Walks the def's body to ?MARK, stepping the left-hand side as bend2's
// checker does: a lambda applies it to its variable, a lambda-match extends
// it by the constructor. The binders open for a match are the lambdas
// directly above the hole: a match on one of them closes the ones before it.
function locate(book: Book, tlds: Record<Name, TLD>, k: Name, def: Def): { cols: HTerm[] | null; pending: number[] } | null {
  if (def.x > 0 || def.v === null) {
    return null;
  }
  let found: { lhs: LHS; pending: number[] } | null = null;
  const walk = (tm: HTerm, lhs: LHS, d: number, pend: number[]): void => {
    if (found !== null) {
      return;
    }
    const t = B.term_force(tm);
    switch (t.$) {
      case "Hol": {
        if (t.k === MARK) {
          found = { lhs, pending: pend };
        }
        return;
      }
      case "Lam": {
        const x: HTerm = B.Var(t.k, d);
        if (lhs.n > 0) {
          walk(t.f(x), { t: B.term_apply(lhs.t, x), n: lhs.n - 1 }, d + 1, pend.concat([d]));
        } else {
          walk(t.f(x), lhs, d + 1, []);
        }
        return;
      }
      case "Mat": {
        const ctr = B.book_ctr(book, t.k);
        const arm = lhs.n > 0 && ctr !== null ? { t: B.lhs_ext(lhs.t, t.k, ctr.n), n: lhs.n - 1 + ctr.n } : lhs;
        walk(t.h, arm, d, []);
        walk(t.m, lhs, d, []);
        return;
      }
      case "Let": {
        for (const v of t.v) {
          walk(v, lhs, d, []);
        }
        const xs = t.k.map((x, j): HTerm => B.Var(x, d + j));
        walk(t.f(xs), lhs, d + t.k.length, []);
        return;
      }
      case "All": {
        walk(t.A, lhs, d, []);
        walk(t.B(B.Var(t.k, d)), lhs, d + 1, []);
        return;
      }
      case "App": {
        walk(t.f, lhs, d, []);
        walk(t.x, lhs, d, []);
        return;
      }
      case "ADT":
      case "Ctr": {
        for (const x of t.x) {
          walk(x, lhs, d, []);
        }
        return;
      }
      case "Eql": {
        walk(t.a, lhs, d, []);
        walk(t.b, lhs, d, []);
        walk(t.T, lhs, d, []);
        return;
      }
      case "Rwt": {
        walk(t.e, lhs, d, []);
        walk(t.p, lhs, d, []);
        walk(t.f, lhs, d, []);
        return;
      }
      case "Ann": {
        walk(t.x, lhs, d, []);
        walk(t.T, lhs, d, []);
        return;
      }
      case "Typ": {
        walk(t.g, lhs, d, []);
        return;
      }
      case "Min": {
        walk(t.a, lhs, d, []);
        walk(t.b, lhs, d, []);
        return;
      }
      default: {
        return;
      }
    }
  };
  walk(def.v, { t: B.Ref(k), n: def.n }, 0, []);
  if (found === null) {
    return null;
  }
  const { lhs, pending } = found as { lhs: LHS; pending: number[] };
  if (lhs.n !== 0) {
    return { cols: null, pending };
  }
  const cols: HTerm[] = [];
  let cur = B.term_force(lhs.t);
  while (cur.$ === "App") {
    cols.unshift(cur.x);
    cur = B.term_force(cur.f);
  }
  return { cols, pending };
}

// the variables strictly inside a column's pattern
export function sub_vars(col: HTerm, top: boolean = true): Array<Extract<HTerm, { $: "Var" }>> {
  const t = B.term_strip(col);
  if (t.$ === "Var") {
    return top ? [] : [t];
  }
  if (t.$ === "Ctr") {
    return t.x.flatMap((x) => sub_vars(x, false));
  }
  return [];
}

// whether a context variable can be written in the source at the hole
export function visible(info: HoleInfo, i: number): boolean {
  const k = info.bnd[i];
  return k !== undefined && /^[A-Za-z][A-Za-z0-9_]*$/.test(k) && info.bnd.lastIndexOf(k) === i;
}
