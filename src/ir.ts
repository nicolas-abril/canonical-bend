// Canonical's input format (canonical-compat's IRDecl, IRExpr, IRSpine and
// IREquation), as the JSON its serde derives read.
//
// An expression is an n-ary, beta-normal, eta-long lambda: `params lets .
// head args`. Read as a type it is an n-ary Pi-type whose params carry the
// domain types. A problem is one declaration whose type is the goal: its
// params are the local hypotheses and its lets are the definitions in scope.
// A let with a type may head a term the search builds; a let's equations are
// its reduction rules.

// `usage` is the engine's addition to the format (canonical_core::linear):
// how often the variable may be used where uses count (0 erased, 1 once, 2
// any number), and, as a parameter, whether its argument counts at all (0:
// it does not); `uses` names params declared beside it that a use of it also
// uses. Left out, nothing is restricted.
export type IRUsage = { quantity: 0 | 1 | 2; uses: string[] };
export type IRDecl = { name: string; typ: IRExpr | null; equations: IREquation[]; usage?: IRUsage };
export type IRExpr = { params: IRDecl[]; lets: IRDecl[]; spine: IRSpine };
export type IRSpine = { head: string; args: IRExpr[] };

// `is_redex`: the search never builds a term the left side matches (terms are
// kept in normal form). `speculative`: a metavariable that blocks the match
// leaves the term stuck instead of rigid.
export type IREquation = { lhs: IRSpine; rhs: IRSpine; is_redex: boolean; speculative: boolean };

export function decl(name: string, typ: IRExpr | null = null, equations: IREquation[] = []): IRDecl {
  return { name, typ, equations };
}

export function used(d: IRDecl, quantity: 0 | 1 | 2, uses: string[] = []): IRDecl {
  if (quantity !== 2 || uses.length > 0) {
    d.usage = { quantity, uses };
  }
  return d;
}

export function expr(spine: IRSpine, params: IRDecl[] = []): IRExpr {
  return { params, lets: [], spine };
}

export function spine(head: string, args: IRExpr[] = []): IRSpine {
  return { head, args };
}

// a symbol alone, as an argument: a variable, a wildcard or a nullary constant
export function atom(head: string): IRExpr {
  return expr(spine(head));
}

// A pattern position that matches anything and binds nothing.
export const WILD = "*";

export function spine_show(s: IRSpine): string {
  return s.head + s.args.map((a) => {
    const t = expr_show(a);
    return a.params.length === 0 && a.spine.args.length === 0 ? " " + t : " (" + t + ")";
  }).join("");
}

export function expr_show(e: IRExpr): string {
  const lam = e.params.length === 0 ? "" : "λ " + e.params.map((p) => p.name).join(" ") + " ↦ ";
  return lam + spine_show(e.spine);
}

export function type_show(e: IRExpr): string {
  const dom = e.params.map((p) => "(" + p.name + " : " + (p.typ === null ? "*" : type_show(p.typ)) + ") → ").join("");
  return dom + spine_show(e.spine);
}
