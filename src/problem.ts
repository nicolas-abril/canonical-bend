// One hole as a Canonical problem, and a Canonical term back as Bend source.
//
// The problem is a declaration whose type is the goal. Its params are the
// hole's local variables, the induction hypotheses the hole may use and the
// goal's own binders; its lets are the definitions in scope: datatypes,
// constructors, equality, and the defs, each with its reduction rules and,
// if it is a premise, its type.

import { B, type HTerm, type LTerm, type Name } from "./bend.ts";
import { mentions } from "./forward.ts";
import { TODO, sub_vars, visible, type HoleInfo } from "./holes.ts";
import * as IR from "./ir.ts";
import { EQ, MIN, PI, QUANT, QUAS, REFL, RW, TYPE, Translator, Unsupported, quantity, scope_nil, type Scope } from "./translate.ts";
import { unnamed, untoken } from "./trim.ts";

export type Options = {
  premises: string[];       // --premise
  only_premises: boolean;   // --only-premises
  linear: boolean;          // the engine counts uses (not with --no-linear)
  avoid: Set<string>;       // defs never used: their statements were found false
  side: boolean;            // a lemma's equation arguments may be left as holes
  narrow: boolean;          // the premises the goal names are searched first
};

// A recursive call of the hole's def that bend2's descent accepts: the
// columns before `col` passed as they are, the variable y (a strict part of
// that column's pattern) in its place, the parameters after it free.
export type IH = { name: string; prefix: HTerm[]; y: HTerm };

export type Problem = {
  decl: IR.IRDecl;
  tr: Translator;
  locals: Map<string, number>;   // a local's IR name to its context index
  ihs: Map<string, IH>;
  gctrs: Map<string, Name>;   // the goal's constructors at the goal's type, by their names in the problem
  plain: IR.IRDecl | null;       // the problem with no side goals, when `decl` has some
  bytes?: number;                // the size of `decl` as JSON, once asked
  sides: Map<string, string>;    // a symbol whose equation arguments are side goals, to the symbol it stands for
  binders: string[];             // the IR names of the goal's own binders
  forced: Map<string, number[]>; // a def given with the token applied: the positions the search does not write
  token: number | null;          // the token's context index, when `forced` has defs
  notes: string[];
};

const EQUALS = ["Equal.sym", "Equal.trans", "Equal.cong"];

// Side goals. A lemma with an equation among its hypotheses is also given
// with that hypothesis as a goal of its own: the search then proposes the
// lemma's use alone, and the equation is a hole the solver fills after it
// (by {==}, by rewriting, by a search of its own). Its proof written out is
// larger than the use of the lemma, and the search goes by size.
const SIDE = "%Side";     // the type of an equation left for later
const QED = "%qed";       // its one value, printed as a hole

function names(e: IR.IRExpr, name: string): boolean {
  return e.spine.head === name || e.spine.args.some((a) => names(a, name)) || e.params.some((q) => q.typ !== null && names(q.typ, name));
}

// The declaration with its equation hypotheses as side goals, or null when
// it has none (one that a later type speaks of stays as it is).
function side_variant(d: IR.IRDecl): IR.IRDecl | null {
  const typ = d.typ;
  if (typ === null) {
    return null;
  }
  let any = false;
  const params = typ.params.map((q, j) => {
    const T = q.typ;
    if (T === null || T.params.length > 0 || T.spine.head !== EQ || q.usage?.quantity === 0
      || names(IR.expr(typ.spine), q.name) || typ.params.slice(j + 1).some((r) => r.typ !== null && names(r.typ, q.name))) {
      return q;
    }
    any = true;
    return { ...q, typ: IR.expr(IR.spine(SIDE, T.spine.args)) };
  });
  // (a result that is one of its own parameters applied fits every goal:
  // with its equations left open it says nothing)
  if (!any || typ.params.some((q) => q.name === typ.spine.head)) {
    return null;
  }
  return { name: "%s:" + d.name, typ: { ...typ, params }, equations: [] };
}

function side_specials(linear: boolean): IR.IRDecl[] {
  const dead = (d: IR.IRDecl) => linear ? IR.used(d, 0) : d;
  const ps = () => [dead(IR.decl("T", IR.atom(TYPE))), dead(IR.decl("a", IR.atom("T"))), dead(IR.decl("b", IR.atom("T")))];
  return [
    IR.decl(SIDE, IR.expr(IR.spine(TYPE), ps())),
    IR.decl(QED, IR.expr(IR.spine(SIDE, [IR.atom("T"), IR.atom("a"), IR.atom("b")]), ps())),
  ];
}

function premise_key(info: HoleInfo, name: string): Name | null {
  if (info.book.tlds[name]?.$ === "Def") {
    return name;
  }
  for (const k of Object.keys(info.book.tlds)) {
    if (info.book.tlds[k].$ === "Def" && (B.name_show(info.file, k) === name || B.name_key(k) === name)) {
      return k;
    }
  }
  return null;
}

// The context variables an argument consumes when it is passed where uses
// count: a variable, or the variables in the fields of a constructor that
// are not erased. A shape not understood consumes nothing here, which only
// leaves more for bend2 to refuse.
function consumed(info: HoleInfo, t: HTerm, out: number[]): void {
  const s = B.term_strip(t);
  if (s.$ === "Var") {
    out.push(s.i);
  } else if (s.$ === "Ctr") {
    const ctr = B.book_ctr(info.book, s.k);
    const adt = ctr === null ? undefined : info.book.tlds[ctr.f];
    if (ctr === null || adt === undefined || adt.$ !== "ADT") {
      return;
    }
    const doms = B.tele_unbind(info.book, ctr.T).doms;
    if (doms.length !== adt.n + s.x.length) {
      return;
    }
    s.x.forEach((x, j) => {
      if (doms[adt.n + j][0].$ !== "None") {
        consumed(info, x, out);
      }
    });
  }
}

// Throws Unsupported when the goal is outside the fragment. `live`: bend2
// counts uses at the hole (a hole in an erased position is free of that).
// `spent`: the linear variables the term around the hole already consumes.
// `side`: side goals may be left (not in a side goal itself).
export function problem_build(info: HoleInfo, opts: Options, live: boolean, spent?: Set<number>, side: boolean = true): Problem {
  const book = info.book;
  const tr = new Translator(book);
  tr.linear = opts.linear && live;
  tr.depth = info.bnd.length;
  const notes: string[] = [];

  // the context: a variable the source cannot name still appears in types
  let sc: Scope = scope_nil(info.bnd.length);
  const locals = new Map<string, number>();
  for (const [i, a] of info.vars) {
    let name = visible(info, i) ? a.k : "~" + String(i);
    for (let n = 1; sc.names.has(name); n++) {
      name = a.k + String(n);
    }
    sc.vars.set(i, { name, ty: a.T, shape: tr.shape(a.T, info.bnd.length) });
    sc.names.add(name);
    locals.set(name, i);
  }

  tr.seeding = true;
  tr.lossy = true;
  const goal = tr.type(info.goal, sc);
  const params: IR.IRDecl[] = [];
  for (const [i, a] of info.vars) {
    const name = (sc.vars.get(i) as { name: string }).name;
    const d = IR.decl(name);
    if (visible(info, i)) {
      tr.guard(() => {
        d.typ = tr.type(a.T, sc);
      }, (why) => notes.push(a.k + " is not used: its type has " + why));
    }
    params.push(tr.linear ? IR.used(d, spent?.has(i) === true && a.q.$ === "Lone" ? 0 : quantity(a.q)) : d);
  }
  tr.seeding = false;

  // induction hypotheses
  const ihs = new Map<string, IH>();
  const tld = info.tld;
  if (tld !== null && info.cols !== null && tld.u !== true) {
    const cols = info.cols;
    const plain = (t: HTerm): boolean => {
      const s = B.term_strip(t);
      return s.$ === "Var" ? visible(info, s.i) : s.$ === "Ctr" && s.x.every(plain);
    };
    for (let j = 0; j < cols.length && j < info.qs.length; j++) {
      if (info.qs[j].$ !== "None" && cols.slice(0, j).every(plain)) {
        for (const y of sub_vars(cols[j])) {
          if (!visible(info, y.i)) {
            continue;
          }
          tr.guard(() => {
            const prefix = cols.slice(0, j);
            const dom = B.tele_head(book, B.tele_fill(book, tld.T, prefix, info.ctx), info.ctx).A;
            const yT = (sc.vars.get(y.i) as { ty: HTerm }).ty;
            if (!B.term_compare("LE", book, yT, dom, info.bnd.length)) {
              return;
            }
            const name = "%ih" + String(ihs.size);
            const typ = tr.type(B.tele_fill(book, tld.T, prefix.concat([y]), info.ctx), sc);
            // the call passes the columns before y, and y: it uses their variables
            const uses: number[] = [];
            prefix.concat([y]).forEach((c, k) => {
              if (info.qs[k].$ !== "None") {
                consumed(info, c, uses);
              }
            });
            const names = uses.map((i) => sc.vars.get(i)?.name).filter((n): n is string => n !== undefined);
            params.push(tr.linear ? IR.used(IR.decl(name, typ), 2, names) : IR.decl(name, typ));
            ihs.set(name, { name, prefix, y });
          }, (why) => notes.push("no induction hypothesis on " + y.k + ": " + why));
        }
      }
    }
  }

  // The goal's own constructors with their parameters filled in from the
  // goal (what Lean's front end calls destructing the goal). A field's type
  // that speaks of the fields before it, like the equation about a witness,
  // is then part of the problem's statement, and the search computes with
  // it; through the constructor's general type it would be a type the search
  // builds, which it does not compute in.
  const gctrs = new Map<string, Name>();
  const bases: IR.IRDecl[] = [];
  tr.guard(() => {
    const G = B.term_force(B.term_wnf(book, info.goal));
    if (G.$ !== "ADT") {
      return;
    }
    for (const ctr of B.book_adt(book, G, info.ctx).c.slice(0, 4)) {
      let tel = B.tele_fill(book, ctr.T, G.x, info.ctx);
      let dependent = false;
      for (let j = 0; j < ctr.n; j++) {
        const all = B.tele_head(book, tel, info.ctx);
        dependent = dependent || mentions(B.term_lower(all.A, info.bnd.length + j), info.bnd.length, info.bnd.length + j);
        tel = all.B(B.Var(all.k, info.bnd.length + j));
      }
      tr.guard(() => {
        const name = "%ctr" + String(gctrs.size);
        const d = IR.decl(name, tr.type(B.tele_fill(book, ctr.T, G.x, info.ctx), sc));
        if (dependent) {
          params.push(d);
          gctrs.set(name, ctr.k);
        } else if (side_variant(d) !== null) {
          // the constructor itself does as well as this one, but for a
          // field that is an equation, which can then be a side goal
          bases.push(d);
          gctrs.set(name, ctr.k);
        }
      }, () => {});
    }
  }, () => {});

  tr.lossy = false;

  // premises: the defs the goal and the context name, the equality lemmas,
  // the defs above the hole outside Base, and the ones asked for (a
  // template only if the goal or the context names it: its calls are for
  // types, a live one needs closed ~ arguments)
  const premises = new Set<Name>(tr.mentioned);
  for (const k of EQUALS) {
    if (book.tlds[k]?.$ === "Def") {
      premises.add(k);
    }
  }
  // from an Empty in the context, anything
  if (tr.globals.has("@Empty") && book.tlds["Empty.absurd"]?.$ === "Def") {
    premises.add("Empty.absurd");
  }
  if (!opts.only_premises) {
    for (const k of Object.keys(book.tlds)) {
      const t = book.tlds[k];
      if (t.$ === "Def" && t.b !== true && t.v !== null && t.x === 0 && !k.includes("~")) {
        premises.add(k);
      }
    }
  }
  for (const p of opts.premises) {
    const k = premise_key(info, p);
    if (k === null) {
      notes.push("premise " + p + " is not a def in scope");
    } else {
      premises.add(k);
    }
  }
  premises.delete(info.def);
  for (const k of opts.avoid) {
    premises.delete(k);
  }
  for (const k of premises) {
    const t = book.tlds[k];
    if (t.$ === "Def" && t.u !== true && (t.x === 0 || tr.mentioned.has(k)) && (t.v !== null || t.b === true)) {
      tr.premise(k);
    }
  }

  let lets = tr.lets();
  const sides = new Map<string, string>();
  const bare = { params: params.concat(goal.params), lets, spine: goal.spine };
  if (opts.side && side) {
    const more: IR.IRDecl[] = [];
    for (const g of tr.globals.values()) {
      const v = g.kind === "def" && g.typed && !EQUALS.includes(g.key) ? side_variant(g.decl) : null;
      if (v !== null) {
        more.push(v);
        sides.set(v.name, g.name);
      }
    }
    // a hypothesis or an induction hypothesis with an equation to prove: a
    // use of its variant is a use of it
    for (const d of params.concat(bases)) {
      const v = side_variant(d);
      if (v !== null) {
        const uses = (d.usage?.uses ?? []).concat(locals.has(d.name) ? [d.name] : []);
        params.push(tr.linear ? IR.used(v, ihs.has(d.name) ? d.usage?.quantity ?? 2 : 2, uses) : v);
        sides.set(v.name, d.name);
      }
    }
    if (sides.size > 0) {
      lets = lets.concat(side_specials(tr.linear), more);
    }
  }
  let full: IR.IRExpr = { params: params.concat(goal.params), lets, spine: goal.spine };
  let plain: IR.IRExpr | null = sides.size > 0 ? bare : null;

  // the token: the one hypothesis of a datatype with no values (trim.ts)
  let forced = new Map<string, number[]>();
  let token: number | null = null;
  const tok = token_find(info, tr, sc);
  if (tok !== null) {
    const defs = new Set<string>();
    for (const g of tr.globals.values()) {
      if (g.kind === "def") {
        defs.add(g.name);
      }
    }
    for (const [v, g] of sides) {
      if (defs.has(g)) {
        defs.add(v);
      }
    }
    const a = untoken(full, tok.name, tok.adt, defs, tok.ctrs);
    const b = plain === null ? null : untoken(plain, tok.name, tok.adt, defs, tok.ctrs);
    if (a !== null && (plain === null || b !== null)) {
      full = a.typ;
      plain = b === null ? null : b.typ;
      forced = a.forced;
      token = tok.i;
    }
  }

  // the symbols nothing names
  const eqs = [EQ, REFL, RW].concat(EQUALS.filter((k) => !opts.premises.some((p) => premise_key(info, p) === k)).map((k) => tr.globals.get("@" + k)?.name ?? "@" + k));
  const trim = (t: IR.IRExpr): IR.IRExpr => unnamed(unnamed(t, eqs), [QUANT, MIN, ...QUAS]);
  const decl = IR.decl("goal", trim(full));
  return { decl, plain: plain === null ? null : IR.decl("goal", trim(plain)), tr, locals, ihs, gctrs, sides, binders: goal.params.map((p) => p.name), forced, token, notes: notes.concat(tr.notes) };
}

// The token of the context: a visible hypothesis, usable any number of
// times, of a datatype with no parameters and no values (every constructor
// takes one of its own), when it is the only hypothesis of that type.
function token_find(info: HoleInfo, tr: Translator, sc: Scope): { i: number; name: string; adt: string; ctrs: Set<string> } | null {
  const book = info.book;
  let out: { i: number; name: string; adt: string; ctrs: Set<string> } | null = null;
  const seen = new Map<Name, number>();
  for (const [i, a] of info.vars) {
    let T: HTerm;
    try {
      T = B.term_force(B.term_wnf(book, a.T));
    } catch {
      continue;
    }
    if (T.$ !== "ADT" || T.x.length !== 0) {
      continue;
    }
    const key = T.k;
    seen.set(key, (seen.get(key) ?? 0) + 1);
    const adt = book.tlds[key];
    if (adt === undefined || adt.$ !== "ADT" || adt.n !== 0 || !visible(info, i) || (tr.linear && a.q.$ !== "Many")) {
      continue;
    }
    const own = (t: HTerm): boolean => {
      const s = B.term_force(B.term_wnf(book, t));
      return s.$ === "ADT" && s.k === key;
    };
    const barren = adt.c.every((c) => B.tele_unbind(book, c.T).doms.some((d) => d[0].$ !== "None" && own(d[2])));
    const g = [...tr.globals.values()].find((x) => x.kind === "adt" && x.key === key);
    if (!barren || g === undefined || out !== null) {
      continue;
    }
    const ctrs = new Set<string>();
    for (const x of tr.globals.values()) {
      if (x.kind === "ctr" && adt.c.some((c) => c.k === x.key)) {
        ctrs.add(x.name);
      }
    }
    out = { i, name: (sc.vars.get(i) as { name: string }).name, adt: g.name, ctrs };
  }
  if (out === null) {
    return null;
  }
  const T = B.term_force(B.term_wnf(book, (info.vars.find(([i]) => i === out!.i) as [number, { T: HTerm }])[1].T));
  return T.$ === "ADT" && seen.get(T.k) === 1 ? out : null;
}

// Printing
// --------

type Bound = { k: Name; i: number };

function lt(t: object): LTerm {
  return t as LTerm;
}

// The names a binder must not take at the hole: everything the file can
// name, so that no global is captured.
export function names_taken(info: HoleInfo): Set<string> {
  const out = new Set<string>();
  for (const k of Object.keys(info.book.tlds)) {
    out.add(B.name_show(info.file, k));
  }
  for (const k of Object.keys(info.book.ctrs)) {
    out.add(B.name_show(info.file, k));
  }
  return out;
}

// A term Canonical found, as Bend source for the hole: a statement when
// `stmt`, else an expression that can stand anywhere. Null when the term has
// no spelling at the hole.
// `plus`: a lambda whose variable the term names more than once is written
// `+x => ..` (bend2 takes that for a variable of data).
export function solution_show(p: Problem, info: HoleInfo, taken: Set<string>, term: IR.IRSpine, stmt: boolean, plus: boolean = false): string | null {
  const count = (t: unknown, i: number): number => {
    if (typeof t !== "object" || t === null) {
      return 0;
    }
    const o = t as Record<string, unknown>;
    if (o.$ === "Var" && o.i === i) {
      return 1;
    }
    let n = 0;
    for (const v of Array.isArray(t) ? t : Object.values(o)) {
      n += count(v, i);
    }
    return n;
  };
  const fresh = (base: string, bnd: Name[]): string => {
    const b = /^[A-Za-z][A-Za-z0-9_]*$/.test(base) ? base : "x";
    let name = b;
    for (let n = 1; bnd.includes(name) || taken.has(name); n++) {
      name = b + String(n);
    }
    return name;
  };

  // the side goals left in the term
  let left = 0;

  const lam = (e: IR.IRExpr, env: Map<string, Bound>, bnd: Name[]): LTerm => {
    if (e.params.length === 0) {
      return go(e.spine, env, bnd);
    }
    const env2 = new Map(env);
    const bnd2 = bnd.slice();
    const ks: Bound[] = [];
    for (const q of e.params) {
      const b = { k: fresh(q.name, bnd2), i: bnd2.length };
      env2.set(q.name, b);
      bnd2.push(b.k);
      ks.push(b);
    }
    return ks.reduceRight((f, b) => lt(plus && count(f, b.i) > 1 ? { $: "Lam", k: b.k, i: b.i, f, q: B.Many() } : { $: "Lam", k: b.k, i: b.i, f }), go(e.spine, env2, bnd2));
  };

  const app = (f: LTerm, xs: LTerm[]): LTerm => xs.reduce((g, x) => lt({ $: "App", f: g, x }), f);

  const go = (s: IR.IRSpine, env: Map<string, Bound>, bnd: Name[]): LTerm => {
    const arg = (j: number): LTerm => lam(s.args[j], env, bnd);
    const args = (): LTerm[] => s.args.map((_, j) => arg(j));
    const whole = p.sides.get(s.head);
    if (whole !== undefined) {
      return go(IR.spine(whole, s.args), env, bnd);
    }
    if (s.head === QED) {
      left += 1;
      return lt({ $: "Hol", k: TODO.slice(1) });
    }
    const b = env.get(s.head);
    if (b !== undefined) {
      return app(lt({ $: "Var", k: b.k, i: b.i }), args());
    }
    const ih = p.ihs.get(s.head);
    if (ih !== undefined) {
      const pre = ih.prefix.concat([ih.y]).map((c) => B.term_lower(c, bnd.length));
      return app(lt({ $: "Ref", k: info.def }), pre.concat(args()));
    }
    const gc = p.gctrs.get(s.head);
    if (gc !== undefined) {
      return lt({ $: "Ctr", k: gc, x: args() });
    }
    const g = p.tr.globals.get(s.head);
    if (g !== undefined) {
      switch (g.kind) {
        case "def": {
          // the token goes back where the def takes it
          const xs = args();
          for (const j of p.token === null ? [] : p.forced.get(s.head) ?? []) {
            xs.splice(j, 0, lt({ $: "Var", k: info.bnd[p.token as number], i: p.token as number }));
          }
          return app(lt({ $: "Ref", k: g.key }), xs);
        }
        case "adt": return lt({ $: "ADT", k: g.key, x: args(), r: [] });
        case "ctr": return lt({ $: "Ctr", k: g.key, x: args().slice(g.np) });
      }
    }
    const l = p.tr.lits.get(s.head);
    if (l !== undefined) {
      return lt({ $: "Lit", k: l.lit.k, v: l.lit.v });
    }
    const o = p.tr.opqs.get(s.head);
    if (o !== undefined) {
      if (!o.spelled) {
        throw new Unsupported("a term with no spelling at the hole");
      }
      return B.term_lower(o.tm, bnd.length);
    }
    switch (s.head) {
      case TYPE: return lt({ $: "Typ", g: { $: "Qua", q: B.Lone() } });
      case QUANT: return lt({ $: "Qnt" });
      case MIN: return lt({ $: "Min", a: arg(0), b: arg(1) });
      case EQ: return lt({ $: "Eql", T: arg(0), a: arg(1), b: arg(2) });
      case REFL: return lt({ $: "Rfl" });
      case PI: {
        const q = s.args[1].params[0];
        const k = fresh(q.name, bnd);
        const env2 = new Map(env).set(q.name, { k, i: bnd.length });
        return lt({ $: "All", q: B.Lone(), k, i: bnd.length, A: arg(0), B: go(s.args[1].spine, env2, bnd.concat([k])) });
      }
      case RW: {
        // %e : P; body: the motive binds "_" for the equation's right side
        const P = s.args[4];
        const env2 = new Map(env).set(P.params[0].name, { k: "_", i: bnd.length });
        const body = go(P.spine, env2, bnd.concat(["_", ""]));
        const motive = lt({ $: "Lam", k: "_", i: bnd.length, f: lt({ $: "Lam", k: "", i: bnd.length + 1, f: body }) });
        // bend2 infers the equation's type: a rewrite or a {==} there has
        // none to infer, and is annotated
        const eh = s.args[3].spine.head;
        const e = eh === RW || eh === REFL ? lt({ $: "Ann", x: arg(3), T: lt({ $: "Eql", T: arg(0), a: arg(1), b: arg(2) }) }) : arg(3);
        return lt({ $: "Rwt", e, p: motive, f: arg(5) });
      }
      default: {
        const q = QUAS.indexOf(s.head);
        if (q >= 0) {
          return lt({ $: "Qua", q: [B.None(), B.Lone(), B.Many()][q] });
        }
        throw new Unsupported("a symbol with no spelling (" + s.head + ")");
      }
    }
  };

  const env = new Map<string, Bound>();
  for (const [name, i] of p.locals) {
    env.set(name, { k: info.bnd[i], i });
  }
  try {
    const top = lam(IR.expr(term, p.binders.map((k) => IR.decl(k))), env, info.bnd.slice());
    const text = B.term_show(top, stmt ? -1 : 2, info.bnd.slice(), info.file);
    // a name the source cannot write (an unnamed local, a template's
    // instance), or a hole that is not a side goal, outside the literals
    let bare = text.replace(/"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)+'/g, '""');
    if (left > 0) {
      if (bare.split(TODO).length - 1 !== left) {
        return null;
      }
      bare = bare.split(TODO).join("");
    }
    return /[\^?]|\w~|~\d/.test(bare) ? null : text;
  } catch (e) {
    if (e instanceof Unsupported) {
      return null;
    }
    throw e;
  }
}
