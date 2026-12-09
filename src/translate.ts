// Bend 2 terms to Canonical's IR.
//
// The translation is directed by types, computed with bend2's own evaluator
// (term_wnf): a term is eta-expanded as far as its type says, a constructor
// gets its datatype's parameters back from the type it is checked at (bend2
// leaves them out of the term), and a def's reduction rules are read off its
// flattened body, the tree of lambdas and lambda-matches bend2 checks.
//
// Nothing of a goal is refused. A literal (a U32, an F32, a String, a Nat
// too large to spell as successors) is a constant that unfolds one layer, as
// bend2's own lit_step unfolds it; a template is a def like any other where
// it stands in a type; and a term with no counterpart in the IR (a rewrite
// or a match inside a term, a function where the IR's arities have none) is
// an opaque constant, the same one wherever the same term comes back. The
// search then works around what it cannot look into, and bend2 has the last
// word on every candidate anyway.
//
// Canonical has one universe, so every Kind(q) is the one type of types
// (%Type) here; bend2 checks kinds when a candidate is spliced back into the
// file. Quantities do go along (the engine counts uses, see ir.ts): each
// binder of a type carries bend2's own quantity, so that an argument for a -
// parameter is a position where uses do not count, and a binder a term
// introduces is used as often as its type says.

import { B, type Book, type HTerm, type Name, type Quant } from "./bend.ts";
import * as IR from "./ir.ts";

// A term, a type or a def outside the fragment: what refuses it.
export class Unsupported {
  constructor(readonly why: string) {}
}

function no(why: string): never {
  throw new Unsupported(why);
}

// The arity of a symbol and of its parameters, recursively: what eta-long
// form needs to know about a type.
export type Shape = Shape[];

export type VarInfo = { name: string; ty: HTerm; shape: Shape };

// The bound variables in scope, by their index (the depth bend2 binds them
// at), and the IR names taken so far: no binder shadows another.
export type Scope = { vars: Map<number, VarInfo>; names: Set<string>; d: number };

export function scope_nil(d: number = 0): Scope {
  return { vars: new Map(), names: new Set(), d };
}

export type Global = {
  kind: "def" | "adt" | "ctr";
  key: Name;
  name: string;
  ty: HTerm;
  shape: Shape;
  decl: IR.IRDecl;
  typed: boolean;   // its type is wanted: it may head a term of the search
  done: boolean;    // its type and rules were translated
  np: number;       // a constructor's count of datatype parameters
};

// The symbols with no bend2 declaration behind them.
export const TYPE = "%Type";
export const QUANT = "%Quant";
export const PI = "%Pi";
export const MIN = "%min";
export const EQ = "%Eq";
export const REFL = "%refl";
export const RW = "%rw";
export const QUAS = ["&0", "&1", "&2"];

// the type of a type, where a position needs one
function kind(): HTerm {
  return B.Typ(B.Qua(B.Lone()));
}

// Base's equality lemmas are rewrites, which the rules below cannot read off
// a body; what they say is that each lemma computes on {==}. Canonical then
// never builds a detour through one (the symmetry of {==}, a chain with a
// {==} link, a congruence of {==}).
const W = (): IR.IRExpr => IR.atom(IR.WILD);
const RFL = (): IR.IRExpr => IR.expr(IR.spine(REFL, [W(), W()]));
const redex = (lhs: IR.IRSpine, rhs: IR.IRSpine): IR.IREquation => ({ lhs, rhs, is_redex: true, speculative: true });

function equal_rules(key: Name, name: string, arity: number): IR.IREquation[] | null {
  if (key === "Equal.sym" && arity === 4) {
    return [redex(IR.spine(name, [IR.atom("$A"), IR.atom("$a"), W(), RFL()]), IR.spine(REFL, [IR.atom("$A"), IR.atom("$a")]))];
  }
  if (key === "Equal.trans" && arity === 6) {
    return [
      redex(IR.spine(name, [W(), W(), W(), W(), RFL(), IR.atom("$bc")]), IR.spine("$bc")),
      redex(IR.spine(name, [W(), W(), W(), W(), IR.atom("$ab"), RFL()]), IR.spine("$ab")),
    ];
  }
  if (key === "Equal.cong" && arity === 6) {
    return [redex(IR.spine(name, [W(), IR.atom("$B"), IR.atom("$f"), IR.atom("$a"), W(), RFL()]),
      IR.spine(REFL, [IR.atom("$B"), IR.expr(IR.spine("$f", [IR.atom("$a")]))]))];
  }
  return null;
}

export function quantity(q: Quant): 0 | 1 | 2 {
  return q.$ === "None" ? 0 : q.$ === "Lone" ? 1 : 2;
}

// `linear`: with bend2's quantities, as check-eql, check-rfl and check-rwt
// have them: types and endpoints are dead, a rewrite's equation and body
// are not.
function specials(linear: boolean): IR.IRDecl[] {
  const dead = (d: IR.IRDecl) => linear ? IR.used(d, 0) : d;
  const T = () => dead(IR.decl("T", IR.atom(TYPE)));
  const a = () => dead(IR.decl("a", IR.atom("T")));
  const b = () => dead(IR.decl("b", IR.atom("T")));
  const eq = (x: string, y: string) => IR.spine(EQ, [IR.atom("T"), IR.atom(x), IR.atom(y)]);
  return [
    // one universe: the type of types is a type, and so is Quant (an
    // equation between types, or a lemma at A := Type, needs them typed)
    IR.decl(TYPE, IR.atom(TYPE)),
    IR.decl(QUANT, IR.atom(TYPE)),
    IR.decl(PI),
    IR.decl(MIN),
    ...QUAS.map((q) => IR.decl(q, IR.atom(QUANT))),
    // {a == b : T}
    IR.decl(EQ, IR.expr(IR.spine(TYPE), [T(), a(), b()])),
    // {==}
    IR.decl(REFL, IR.expr(eq("a", "a"), [T(), a()])),
    // %e : P; body, bend2's J without the dependence on the evidence: from
    // e : {a == b : T} and body : P(a), a P(b)
    IR.decl(RW, IR.expr(IR.spine("P", [IR.atom("b")]), [
      T(), a(), b(),
      IR.decl("e", IR.expr(eq("a", "b"))),
      dead(IR.decl("P", IR.expr(IR.spine(TYPE), [IR.decl("x", IR.atom("T"))]))),
      IR.decl("body", IR.expr(IR.spine("P", [IR.atom("a")]))),
    ]), [{
      lhs: IR.spine(RW, [IR.atom(IR.WILD), IR.atom(IR.WILD), IR.atom(IR.WILD),
        IR.expr(IR.spine(REFL, [IR.atom(IR.WILD), IR.atom(IR.WILD)])), IR.atom(IR.WILD), IR.atom("$body")]),
      rhs: IR.spine("$body"),
      is_redex: true,
      speculative: true,
    }]),
  ];
}

export type Limits = { globals: number; rules: number; nat: number; ctrs: number; chain: number; text: number };

// A literal as a constant; `open`: it unfolds one layer (lit_step).
export type Literal = { name: string; lit: Extract<HTerm, { $: "Lit" }>; decl: IR.IRDecl; open: boolean; done: boolean };

// A term kept whole. `spelled`: it stands where the hole's own variables
// are the only ones in scope, so it can be written back as it is.
export type Opaque = { name: string; tm: HTerm; decl: IR.IRDecl; spelled: boolean; why: string };

export class Translator {
  readonly globals = new Map<string, Global>();
  readonly notes: string[] = [];
  // the defs named while `seeding` is on (the goal and the context)
  readonly mentioned = new Set<Name>();
  seeding = false;
  // whether binders carry their quantities to the engine
  linear = false;
  // literals and opaque terms, by IR name
  readonly lits = new Map<string, Literal>();
  readonly opqs = new Map<string, Opaque>();
  // while on, a term outside the IR is kept as an opaque constant instead
  // of refusing what holds it (the goal and the context: their variables
  // are the hole's); `depth` is the depth of the hole's scope
  lossy = false;
  depth = 0;
  private opq_keys = new Map<string, Opaque>();
  private work: Global[] = [];
  private lit_work: Literal[] = [];
  private pats = 0;

  // nat: the largest Nat written as successors; chain: the largest that
  // unfolds at all; text: the longest String that unfolds
  constructor(readonly book: Book, readonly lim: Limits = { globals: 400, rules: 64, nat: 64, ctrs: 24, chain: 512, text: 64 }) {}

  wnf(t: HTerm): HTerm {
    return B.term_force(B.term_wnf(this.book, t));
  }

  unapply(tm: HTerm): [HTerm, HTerm[]] {
    const xs: HTerm[] = [];
    let cur = B.term_strip(tm);
    while (cur.$ === "App") {
      xs.push(cur.x);
      cur = B.term_strip(cur.f);
    }
    return [cur, xs.reverse()];
  }

  shape(T: HTerm, d: number): Shape {
    const out: Shape = [];
    let t = this.wnf(T);
    while (t.$ === "All") {
      out.push(this.shape(t.A, d));
      t = this.wnf(t.B(B.Var(t.k, d)));
      d += 1;
    }
    return out;
  }

  // Globals
  // -------

  private global(kind: Global["kind"], key: Name, ty: HTerm, np: number): Global {
    const name = (kind === "ctr" ? "#" : "@") + key;
    let g = this.globals.get(name);
    if (g === undefined) {
      g = { kind, key, name, ty, shape: this.shape(ty, 0), decl: IR.decl(name), typed: kind !== "def", done: false, np };
      this.globals.set(name, g);
      this.work.push(g);
    }
    return g;
  }

  def(key: Name): Global {
    const tld = this.book.tlds[key];
    if (tld === undefined || tld.$ !== "Def") {
      return no("an unknown name (" + B.name_key(key) + ")");
    }
    if (this.seeding) {
      this.mentioned.add(key);
    }
    return this.global("def", key, tld.T, 0);
  }

  adt(key: Name): Global {
    const tld = this.book.tlds[key];
    if (tld === undefined || tld.$ !== "ADT") {
      return no("an unknown datatype (" + B.name_key(key) + ")");
    }
    const known = this.globals.has("@" + key);
    const g = this.global("adt", key, tld.T, 0);
    // a datatype comes with its constructors: a goal that names it may need
    // them (an enumeration with very many is left to what the goal names)
    if (!known && tld.c.length <= this.lim.ctrs) {
      for (const c of tld.c) {
        this.global("ctr", c.k, c.T, tld.n);
      }
    }
    return g;
  }

  ctr(key: Name): Global {
    const ctr = B.book_ctr(this.book, key);
    if (ctr === null) {
      return no("an unknown constructor (" + B.name_key(key) + ")");
    }
    const adt = this.book.tlds[ctr.f];
    this.adt(ctr.f);
    return this.global("ctr", key, ctr.T, adt.n);
  }

  // A literal, as a constant of its Base type.
  lit(h: Extract<HTerm, { $: "Lit" }>): Literal {
    const name = "'" + h.k + ":" + (h.k === "String" ? JSON.stringify(h.v) : String(h.v));
    let l = this.lits.get(name);
    if (l === undefined) {
      // a word stays closed: its 32 constructors, each with its length as
      // an index, are more than the engine's unifier can hold ({==} is
      // offered first for what bend2 can simply compute)
      const open = h.k === "String" ? [...h.v].length <= this.lim.text : h.k === "Nat" && h.v <= this.lim.chain;
      l = { name, lit: h, decl: IR.decl(name, IR.atom(this.adt(h.k).name)), open, done: false };
      this.lits.set(name, l);
      this.lit_work.push(l);
    }
    return l;
  }

  // A term the IR has no form for, as a constant: the same term (up to the
  // names of its binders) is the same constant.
  // Where the hole's own variables are all that is in scope, it has the
  // type of its position (T), so that the search can pass it to a lemma.
  private opaque(tm: HTerm, T: HTerm, sc: Scope, why: string): IR.IRSpine {
    let key: string;
    try {
      key = B.term_key(B.term_lower(tm, sc.d));
    } catch {
      return no(why);
    }
    let o = this.opq_keys.get(key);
    if (o === undefined) {
      const name = "'opaque:" + String(this.opqs.size);
      o = { name, tm, decl: IR.decl(name), spelled: sc.d === this.depth, why };
      this.opq_keys.set(key, o);
      this.opqs.set(name, o);
      this.notes.push("a term is kept whole (" + why + ")");
      if (o.spelled) {
        const decl = o.decl;
        this.guard(() => {
          decl.typ = this.type(T, sc);
        }, () => {});
      }
    }
    return IR.spine(o.name);
  }

  // A def the search may apply: its type is translated too.
  premise(key: Name): boolean {
    try {
      const g = this.def(key);
      if (!g.typed) {
        g.typed = true;
        if (g.done) {
          g.done = false;
          this.work.push(g);
        }
      }
      return true;
    } catch (e) {
      if (e instanceof Unsupported) {
        return false;
      }
      throw e;
    }
  }

  // Translates the types and the rules of every global reached so far, and
  // of the ones those reach.
  process(): void {
    while (this.work.length > 0) {
      const g = this.work.shift() as Global;
      const full = this.globals.size <= this.lim.globals;
      if (g.typed && g.decl.typ === null) {
        this.guard(() => {
          const typ = this.type(g.ty, scope_nil());
          // a constructor term does not write its datatype's parameters
          for (let j = 0; this.linear && j < g.np && j < typ.params.length; j++) {
            typ.params[j].usage = { quantity: 0, uses: [] };
          }
          g.decl.typ = typ;
        }, (why) => this.notes.push(g.name + " has no type here: " + why));
      }
      if (g.kind === "def" && !g.done && full) {
        this.guard(() => {
          g.decl.equations = this.rules(g);
        }, (why) => this.notes.push(g.name + " does not unfold here: " + why));
      }
      g.done = true;
      this.literals();
    }
    this.literals();
  }

  // The unfolding of every literal reached so far: one layer, which names
  // the literal below it (a String's tail, a Nat's predecessor).
  private literals(): void {
    while (this.lit_work.length > 0) {
      const l = this.lit_work.shift() as Literal;
      if (l.open) {
        this.guard(() => {
          const rhs = this.spine(B.lit_step(l.lit), this.wnf(B.ADT(l.lit.k, [])), scope_nil());
          l.decl.equations = [{ lhs: IR.spine(l.name), rhs, is_redex: false, speculative: true }];
        }, (why) => this.notes.push(l.name + " does not unfold here: " + why));
      }
      l.done = true;
    }
  }

  // The definitions of the problem: the built-in symbols, then the globals.
  lets(): IR.IRDecl[] {
    this.process();
    return specials(this.linear).concat(
      [...this.globals.values()].map((g) => g.decl),
      [...this.lits.values()].map((l) => l.decl),
      [...this.opqs.values()].map((o) => o.decl));
  }

  // Runs f; a term outside the fragment, or one bend2 itself refuses to
  // evaluate, goes to `fail`.
  guard(f: () => void, fail: (why: string) => void): void {
    try {
      f();
    } catch (e) {
      if (e instanceof Unsupported) {
        fail(e.why);
      } else if (typeof e === "object" && e !== null && (e as { $?: string }).$ === "Err") {
        fail("bend2 cannot evaluate it");
      } else if (e instanceof RangeError) {
        fail("it is too deep");
      } else {
        throw e;
      }
    }
  }

  // Binders
  // -------

  bind(sc: Scope, k: Name, ty: HTerm, pattern: boolean = false): [HTerm, Scope, string] {
    let name: string;
    if (pattern) {
      name = "$" + String(this.pats++);
    } else {
      const base = /^[A-Za-z][A-Za-z0-9_]*$/.test(k) ? k : "x";
      name = base;
      for (let n = 1; sc.names.has(name); n++) {
        name = base + String(n);
      }
    }
    const x: HTerm = B.Var(name, sc.d);
    const vars = new Map(sc.vars);
    vars.set(sc.d, { name, ty, shape: this.shape(ty, sc.d) });
    const names = new Set(sc.names);
    names.add(name);
    return [x, { vars, names, d: sc.d + 1 }, name];
  }

  // Types and terms
  // ---------------

  // T, a type, as a Pi-type: its binders with their domains, then its tip.
  type(T: HTerm, sc: Scope): IR.IRExpr {
    const params: IR.IRDecl[] = [];
    let t = this.wnf(T);
    while (t.$ === "All") {
      const dom = this.type(t.A, sc);
      const [x, sc2, name] = this.bind(sc, t.k, t.A);
      // a lambda may take a binder of data as `+x`, whatever its type says
      const q = quantity(t.q);
      params.push(this.linear ? IR.used(IR.decl(name, dom), q === 1 && this.data(t.A, sc) ? 2 : q) : IR.decl(name, dom));
      sc = sc2;
      t = this.wnf(t.B(x));
    }
    return IR.expr(this.spine(t, kind(), sc), params);
  }

  // Whether T is a type of data (of kind Data: its values may be used any
  // number of times), as far as its head says: a datatype declared so, or a
  // variable applied whose type ends in Data.
  private data(T: HTerm, sc: Scope): boolean {
    try {
      let t = B.term_strip(this.wnf(T));
      while (t.$ === "App") {
        t = B.term_strip(this.wnf(t.f));
      }
      const tld = t.$ === "ADT" ? this.book.tlds[t.k] : undefined;
      const ty = t.$ === "Var" ? sc.vars.get(t.i)?.ty : tld?.$ === "ADT" ? tld.T : undefined;
      if (ty === undefined) {
        return false;
      }
      const ret = B.term_strip(B.tele_unbind(this.book, ty).ret);
      const g = ret.$ === "Typ" ? B.term_strip(ret.g) : null;
      return g !== null && g.$ === "Qua" && g.q.$ === "Many";
    } catch {
      return false;
    }
  }

  // tm, of type ty, in eta-long form: `shape` is the arity the position
  // declares (a variable's type may hide more: that is outside the fragment).
  term(tm: HTerm, ty: HTerm, shape: Shape, sc: Scope): IR.IRExpr {
    const params: IR.IRDecl[] = [];
    let T = this.wnf(ty);
    for (let j = 0; j < shape.length; j++) {
      if (T.$ !== "All") {
        return no("a function whose type is not a function type");
      }
      const f = B.term_strip(tm);
      const [x, sc2, name] = this.bind(sc, f.$ === "Lam" ? f.k : T.k, T.A);
      params.push(IR.decl(name));
      tm = f.$ === "Lam" ? f.f(x) : B.term_apply(f, x);
      sc = sc2;
      T = this.wnf(T.B(x));
    }
    if (T.$ === "All") {
      return no("a function where the declared type is a variable");
    }
    return IR.expr(this.spine(tm, T, sc), params);
  }

  // head, of type ty and arity shape, applied to xs
  private apply(head: string, ty: HTerm, shape: Shape, xs: HTerm[], sc: Scope): IR.IRSpine {
    if (xs.length !== shape.length) {
      return no(head + " applied to " + String(xs.length) + " of its " + String(shape.length) + " arguments");
    }
    const args: IR.IRExpr[] = [];
    let T = ty;
    for (let j = 0; j < xs.length; j++) {
      const all = this.wnf(T);
      if (all.$ !== "All") {
        return no(head + " applied past its type");
      }
      args.push(this.term(xs[j], all.A, shape[j], sc));
      T = all.B(xs[j]);
    }
    return IR.spine(head, args);
  }

  // tm, not a function, as a head applied to its arguments; T is its type in
  // weak head normal form (read only where the term does not say its own).
  spine(tm: HTerm, T: HTerm, sc: Scope): IR.IRSpine {
    if (!this.lossy) {
      return this.spine_strict(tm, T, sc);
    }
    try {
      return this.spine_strict(tm, T, sc);
    } catch (e) {
      if (e instanceof Unsupported) {
        // one step of bend2's evaluation may leave a term that has a form
        // (a polymorphic function applied past its own arity)
        try {
          const w = this.wnf(tm);
          if (B.term_key(B.term_lower(w, sc.d)) !== B.term_key(B.term_lower(tm, sc.d))) {
            return this.spine_strict(w, T, sc);
          }
        } catch {}
        return this.opaque(tm, T, sc, e.why);
      }
      if (typeof e === "object" && e !== null && (e as { $?: string }).$ === "Err") {
        return this.opaque(tm, T, sc, "bend2 cannot evaluate it");
      }
      if (e instanceof RangeError) {
        return this.opaque(tm, T, sc, "it is too deep");
      }
      throw e;
    }
  }

  private spine_strict(tm: HTerm, T: HTerm, sc: Scope): IR.IRSpine {
    const [h, xs] = this.unapply(tm);
    switch (h.$) {
      case "Var": {
        const v = sc.vars.get(h.i);
        if (v === undefined) {
          return no("a variable out of scope (" + h.k + ")");
        }
        return this.apply(v.name, v.ty, v.shape, xs, sc);
      }
      case "Ref": {
        const tld = this.book.tlds[h.k];
        if (tld !== undefined && tld.$ === "ADT") {
          if (xs.length !== tld.n) {
            return no("a datatype family as a value");
          }
          const a = this.adt(h.k);
          return this.apply(a.name, a.ty, a.shape, xs, sc);
        }
        const g = this.def(h.k);
        return this.apply(g.name, g.ty, g.shape, xs, sc);
      }
      case "Lam": {
        if (xs.length === 0) {
          return no("a lambda where no function is expected");
        }
        return this.spine(xs.reduce((f, x) => B.term_apply(f, x), h as HTerm), T, sc);
      }
      case "Let": {
        const f = h.f(h.v);
        return this.spine(xs.reduce((g, x) => B.term_apply(g, x), f), T, sc);
      }
      default: {
        break;
      }
    }
    if (xs.length !== 0) {
      return no("an application of a " + h.$);
    }
    switch (h.$) {
      case "Typ": {
        return IR.spine(TYPE);
      }
      case "Qnt": {
        return IR.spine(QUANT);
      }
      case "Qua": {
        return IR.spine(QUAS[{ None: 0, Lone: 1, Many: 2 }[h.q.$]]);
      }
      case "Min": {
        const q: HTerm = B.Qnt();
        return IR.spine(MIN, [this.term(h.a, q, [], sc), this.term(h.b, q, [], sc)]);
      }
      case "All": {
        const A = this.term(h.A, kind(), [], sc);
        const [x, sc2, name] = this.bind(sc, h.k, h.A);
        return IR.spine(PI, [A, IR.expr(this.spine(h.B(x), kind(), sc2), [IR.decl(name)])]);
      }
      case "ADT": {
        if (h.r.length !== 0) {
          return no("a datatype with constructors removed");
        }
        const g = this.adt(h.k);
        return this.apply(g.name, g.ty, g.shape, h.x, sc);
      }
      case "Eql": {
        if (this.shape(h.T, sc.d).length !== 0) {
          return no("an equality of functions");
        }
        return IR.spine(EQ, [this.term(h.T, kind(), [], sc), this.term(h.a, h.T, [], sc), this.term(h.b, h.T, [], sc)]);
      }
      case "Ctr": {
        if (T.$ !== "ADT") {
          return no("a constructor whose type is not a datatype");
        }
        const g = this.ctr(h.k);
        if (B.book_ctr(this.book, h.k)?.f !== T.k || T.r.length !== 0) {
          return no("a constructor of another datatype");
        }
        return this.apply(g.name, g.ty, g.shape, [...T.x, ...h.x], sc);
      }
      case "Lit": {
        if (h.k === "Nat" && h.v <= this.lim.nat) {
          return this.spine(B.lit_step(h), T, sc);
        }
        return IR.spine(this.lit(h).name);
      }
      case "Rfl": {
        if (T.$ !== "Eql") {
          return no("{==} whose type is not an equality");
        }
        return IR.spine(REFL, [this.term(T.T, kind(), [], sc), this.term(T.a, T.T, [], sc)]);
      }
      case "Hol": {
        return no("a hole (?" + h.k + ")");
      }
      case "Rwt": {
        return no("a rewrite inside a term");
      }
      default: {
        return no("a " + h.$ + " inside a term");
      }
    }
  }

  // Rules
  // -----

  // The reduction rules of a def: one equation `f p1 .. pn ↦ body` per leaf
  // of its tree, the patterns built as bend2 builds a def's own left-hand
  // side. A catch-all arm becomes one rule per constructor it stands for, so
  // that it fires only on a constructor, as a lambda-match does.
  private rules(g: Global): IR.IREquation[] {
    const def = this.book.tlds[g.key];
    if (def.$ !== "Def" || def.v === null || def.u === true || def.i !== undefined) {
      return [];
    }
    const given = def.b === true ? equal_rules(g.key, g.name, g.shape.length) : null;
    if (given !== null) {
      return given;
    }
    const book = this.book;
    const ctx = B.ctx_nil();
    const out: IR.IREquation[] = [];
    let skipped = 0;

    const pattern = (p: HTerm, sc: Scope): IR.IRExpr => {
      const t = B.term_strip(p);
      if (t.$ === "Var") {
        const v = sc.vars.get(t.i);
        return IR.atom(v === undefined ? IR.WILD : v.name);
      }
      if (t.$ !== "Ctr") {
        return no("a pattern that is not a constructor");
      }
      const c = this.ctr(t.k);
      const wild = Array.from({ length: c.np }, () => IR.atom(IR.WILD));
      return IR.expr(IR.spine(c.name, wild.concat(t.x.map((x) => pattern(x, sc)))));
    };

    const leaf = (tm: HTerm, T: HTerm, lhs: HTerm, sc: Scope): void => {
      const [, ps] = this.unapply(lhs);
      this.guard(() => {
        const rhs = this.spine(tm, T, sc);
        out.push({
          lhs: IR.spine(g.name, ps.map((p) => pattern(p, sc))),
          rhs,
          is_redex: ps.some((p) => B.term_strip(p).$ === "Ctr"),
          speculative: true,
        });
      }, () => {
        skipped += 1;
      });
    };

    const go = (tm: HTerm, ty: HTerm, lhs: HTerm, sc: Scope): void => {
      if (out.length + skipped > this.lim.rules) {
        return no("more than " + String(this.lim.rules) + " cases");
      }
      const T = this.wnf(ty);
      let t = B.term_strip(tm);
      while (t.$ === "Let") {
        t = B.term_strip(t.f(t.v));
      }
      if (T.$ !== "All") {
        return leaf(t, T, lhs, sc);
      }
      if (t.$ === "Mat" || t.$ === "Efq") {
        const A = this.wnf(T.A);
        if (A.$ !== "ADT") {
          return no("a match on a type that is not a datatype");
        }
        let rem = B.book_adt(book, A, ctx).c.slice();
        let cur: HTerm = t;
        while (true) {
          cur = B.term_strip(cur);
          if (cur.$ === "Mat") {
            const m: Extract<HTerm, { $: "Mat" }> = cur;
            const ctr = rem.find((c) => c.k === m.k);
            if (ctr === undefined) {
              return no("a match on a constructor its type does not have");
            }
            const arm = (tel: HTerm, n: number, xs: HTerm[]): HTerm => {
              if (n === 0) {
                return T.B(B.Ctr(m.k, xs));
              }
              const all = B.tele_head(book, tel, ctx);
              return B.All(all.q, all.k, all.i, all.A, (x: HTerm) => arm(all.B(x), n - 1, xs.concat([x])));
            };
            go(m.h, arm(B.tele_fill(book, ctr.T, A.x, ctx), ctr.n, []), B.lhs_ext(lhs, m.k, ctr.n), sc);
            rem = rem.filter((c) => c.k !== m.k);
            cur = m.m;
            continue;
          }
          if (cur.$ === "Efq") {
            return;
          }
          for (const ctr of rem) {
            let tel = B.tele_fill(book, ctr.T, A.x, ctx);
            let sc2 = sc;
            const xs: HTerm[] = [];
            for (let j = 0; j < ctr.n; j++) {
              const all = B.tele_head(book, tel, ctx);
              const [x, sc3] = this.bind(sc2, all.k, all.A, true);
              xs.push(x);
              sc2 = sc3;
              tel = all.B(x);
            }
            const c: HTerm = B.Ctr(ctr.k, xs);
            go(B.term_apply(cur, c), T.B(c), B.term_apply(lhs, c), sc2);
          }
          return;
        }
      }
      const [x, sc2] = this.bind(sc, T.k, T.A, true);
      go(t.$ === "Lam" ? t.f(x) : B.term_apply(t, x), T.B(x), B.term_apply(lhs, x), sc2);
    };

    go(def.v, def.T, B.Ref(g.key), scope_nil());
    return out;
  }
}
