// What the problem need not say. Canonical searches by size, and every
// symbol that can head a term is a choice at every hole of its type: both
// cost steps by a factor, not a sum.
//
// - Tokens. bend2 has no axioms: an assumption is a def that recurses on an
//   argument of a datatype with no values (the token), and a hypothesis of
//   that type stands for "in a world where these hold". With one such
//   hypothesis `w` in the context, `w` is the argument at every such
//   position (anything else of that type is built from it), so the defs are
//   given with it applied: the search does not write it, the printer does.
// - Symbols nothing names. Bend's equality and its lemmas, and the
//   quantities, when no type or rule of the problem speaks of them.

import * as IR from "./ir.ts";

// The problem cannot be said without the token: it stays as it was.
class Keep extends Error {}

const atomic = (e: IR.IRExpr): boolean => e.params.length === 0 && e.lets.length === 0 && e.spine.args.length === 0;

function spine_names(s: IR.IRSpine, set: Set<string>): boolean {
  return set.has(s.head) || s.args.some((a) => expr_names(a, set));
}

function expr_names(e: IR.IRExpr, set: Set<string>): boolean {
  return spine_names(e.spine, set) || e.params.some((p) => decl_names(p, set)) || e.lets.some((p) => decl_names(p, set));
}

function decl_names(d: IR.IRDecl, set: Set<string>): boolean {
  return (d.typ !== null && expr_names(d.typ, set)) || d.equations.some((q) => spine_names(q.lhs, set) || spine_names(q.rhs, set));
}

// The problem without the lets of `group`, when nothing else names one.
export function unnamed(typ: IR.IRExpr, group: string[]): IR.IRExpr {
  const set = new Set(group);
  const used = spine_names(typ.spine, set) || typ.params.some((p) => decl_names(p, set))
    || typ.lets.some((l) => !set.has(l.name) && decl_names(l, set));
  return used ? typ : { ...typ, lets: typ.lets.filter((l) => !set.has(l.name)) };
}

// The problem with the token `w`, of type `D`, applied to every def of
// `defs` that takes one: `forced` has, by def, the positions left out. The
// lets of `gone` (D's constructors) are dropped, and D with them. Null when
// there is nothing to apply, or when `w` is used some other way.
export function untoken(typ: IR.IRExpr, w: string, D: string, defs: Set<string>, gone: Set<string>): { typ: IR.IRExpr; forced: Map<string, number[]> } | null {
  const forced = new Map<string, number[]>();
  for (const l of typ.lets) {
    if (defs.has(l.name) && l.typ !== null) {
      const at = l.typ.params.flatMap((p, j) => p.typ !== null && atomic(p.typ) && p.typ.spine.head === D ? [j] : []);
      if (at.length > 0) {
        if (l.typ.spine.head === D) {
          return null;
        }
        forced.set(l.name, at);
      }
    }
  }
  if (forced.size === 0) {
    return null;
  }
  const spine = (s: IR.IRSpine, toks: Set<string>): IR.IRSpine => {
    const at = forced.get(s.head);
    let args = s.args;
    if (at !== undefined) {
      if (at.some((j) => args[j] === undefined || !atomic(args[j]) || !toks.has(args[j].spine.head))) {
        throw new Keep();
      }
      args = args.filter((_, j) => !at.includes(j));
    }
    return { head: s.head, args: args.map((a) => expr(a, toks)) };
  };
  const expr = (e: IR.IRExpr, toks: Set<string>): IR.IRExpr => {
    if (e.lets.length > 0) {
      throw new Keep();
    }
    return { params: e.params.map((p) => decl(p, toks)), lets: [], spine: spine(e.spine, toks) };
  };
  const decl = (d: IR.IRDecl, toks: Set<string>): IR.IRDecl => {
    const out: IR.IRDecl = { ...d, typ: d.typ === null ? null : expr(d.typ, toks) };
    if (d.usage !== undefined) {
      out.usage = { quantity: d.usage.quantity, uses: d.usage.uses.filter((u) => u !== w) };
    }
    return out;
  };
  try {
    const lets: IR.IRDecl[] = [];
    for (const l of typ.lets) {
      if (gone.has(l.name) || l.name === D) {
        continue;
      }
      const at = forced.get(l.name);
      if (at === undefined || l.typ === null) {
        lets.push({ ...decl(l, new Set([w])), equations: l.equations.map((q) => ({ ...q, lhs: spine(q.lhs, new Set([w])), rhs: spine(q.rhs, new Set([w])) })) });
        continue;
      }
      // its own token parameters are the token
      const toks = new Set([w, ...at.map((j) => l.typ!.params[j].name)]);
      const params = l.typ.params.filter((_, j) => !at.includes(j)).map((p) => decl(p, toks));
      const equations: IR.IREquation[] = [];
      for (const q of l.equations) {
        // a rule that matches on the token never fires on a variable; one
        // that binds it reads it as `w`
        const pats = at.map((j) => q.lhs.args[j]);
        if (q.lhs.head !== l.name || pats.some((a) => a === undefined)) {
          throw new Keep();
        }
        if (pats.every((a) => atomic(a) && (a.spine.head.startsWith("$") || a.spine.head === IR.WILD))) {
          const ts = new Set([w, ...pats.map((a) => a.spine.head)]);
          equations.push({ ...q, lhs: spine(q.lhs, ts), rhs: spine(q.rhs, ts) });
        }
      }
      lets.push({ ...l, typ: { params, lets: [], spine: spine(l.typ.spine, toks) }, equations });
    }
    const toks = new Set([w]);
    const out: IR.IRExpr = { params: typ.params.filter((p) => p.name !== w).map((p) => decl(p, toks)), lets, spine: spine(typ.spine, toks) };
    // the token, its type or a constructor of it still named: not this way
    const left = new Set([w, D, ...gone]);
    if (spine_names(out.spine, left) || out.params.some((p) => decl_names(p, left)) || out.lets.some((l) => decl_names(l, left))) {
      return null;
    }
    return { typ: out, forced };
  } catch (e) {
    if (e instanceof Keep) {
      return null;
    }
    throw e;
  }
}
