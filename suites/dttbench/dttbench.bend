# DTTBench, the benchmark of type inhabitation problems of Canonical's
# authors (github.com/chasenorman/DTTBench: 31 problems from Lean's standard
# library and Mathlib, stated there in Lean, Rocq, Agda and Twelf), stated in
# Bend 2.
#
# args: --split-depth 0
#
# Every problem is a def whose body is one hole. Above it:
#   # premises: the declarations the search may use besides those the goal
#               names: the hypotheses of the problem in the Lean file
#
# In the Lean file a problem is one closed type: the inductive type it is
# about, its constructors and its recursor are hypotheses of the statement,
# and the answer is a term with no match and no computation in it (the
# benchmark's "pure"). Bend 2 cannot take them as parameters of a def: a
# parameter that is a function is used once, and a recursor is used as often
# as the proof likes. So here they are declarations of the file, shared by
# the problems about the same type:
#
# - a type former (Eq, Le, TransGen, ...) is a datatype with no constructor,
#   its indices being parameters: nothing in it computes;
# - a constructor, a recursor or a lemma of the Lean statement is a def with
#   the Lean hypothesis's type and no content. It takes a first argument
#   `w: W`, where W has no value, and its body is a recursion on `w`: bend2
#   accepts it as a total function, it never unfolds (two calls are equal
#   when their arguments are), and it can be called any number of times.
#   Its other parameters are erased, so a call counts no use of what it is
#   given.
#
# A problem takes `w` too. Read it as: in a world where these declarations
# exist. The search is run with no match of its own (--split-depth 0, the
# `# args:` line above, which suites/run.ts reads): a match on `w` would
# prove anything, and the benchmark asks for a term.
#
# What changed from the Lean file:
# - everything is in Data, Bend's kind of values that may be used many
#   times, where Lean has Type;
# - Or and False are Disj and Fls (Base has an Or, and False{} is a Bool);
#   Nat is N; the lattice of sSup_inter_le is the type L, its order Lle; the
#   equality of types (Eq_mp, Cantor) is TEq; Cantor's A, f, Not and Goal are
#   CA, Cf, CNot and CGoal;
# - a hypothesis that is a lemma about variables of the statement stays a
#   parameter of the def (hp in ReflGen_mono, mono in powerset_mono), used
#   once as bend2 has it.


type W is Data:
  W.more{w: W}


# Equality
# --------

type Eq<-A: Data, -x: A, -y: A> is Data:

def Eq_refl(w: W, -A: Data, -x: A) -> Eq<A, x, x>:
  match w:
    case W.more{v}:
      Eq_refl(v, A, x)

def Eq_rec(w: W, -A: Data, -a1: A, -motive: @a:A -> Eq<A, a1, a> -> Data, -refl: motive(a1, Eq_refl(w, A, a1)), -a2: A, -t: Eq<A, a1, a2>) -> motive(a2, t):
  match w:
    case W.more{v}:
      Eq_rec(v, A, a1, motive, refl, a2, t)

type Pi<-A: Data, -B: A -> Data> is Data:

def Pi_f(w: W, -A: Data, -B: A -> Data, -self: Pi<A, B>, -a: A) -> B(a):
  match w:
    case W.more{v}:
      Pi_f(v, A, B, self, a)

type TEq<-x: Data, -y: Data> is Data:

def TEq_refl(w: W, -x: Data) -> TEq<x, x>:
  match w:
    case W.more{v}:
      TEq_refl(v, x)

def TEq_rec(w: W, -a1: Data, -motive: @a:Data -> TEq<a1, a> -> Data, -refl: motive(a1, TEq_refl(w, a1)), -a2: Data, -t: TEq<a1, a2>) -> motive(a2, t):
  match w:
    case W.more{v}:
      TEq_rec(v, a1, motive, refl, a2, t)

# premises: Eq_refl Eq_rec
def Eq_symm(+w: W, -A: Data, +a: A, +b: A, +h: Eq<A, a, b>) -> Eq<A, b, a>:
  ?TODO

# premises: Eq_refl Eq_rec
def Eq_trans(+w: W, -A: Data, +a: A, +b: A, +c: A, +hab: Eq<A, a, b>, +hbc: Eq<A, b, c>) -> Eq<A, a, c>:
  ?TODO

# premises: Eq_refl Eq_rec
def Eq_congrArg(+w: W, -A: Data, -B: Data, f: A -> B, +a1: A, +a2: A, +h: Eq<A, a1, a2>) -> Eq<B, f(a1), f(a2)>:
  ?TODO

# premises: Eq_refl Eq_rec Pi_f
def Eq_congr(+w: W, -A: Data, -B: Data, +f1: Pi<A, x => B>, +f2: Pi<A, x => B>, +a1: A, +a2: A, +h1: Eq<Pi<A, x => B>, f1, f2>, +h2: Eq<A, a1, a2>) -> Eq<B, Pi_f(w, A, x => B, f1, a1), Pi_f(w, A, x => B, f2, a2)>:
  ?TODO

# premises: Eq_refl Eq_rec Pi_f
def Eq_congrFun(+w: W, -A: Data, -B: A -> Data, +f: Pi<A, B>, +g: Pi<A, B>, +h: Eq<Pi<A, B>, f, g>, +a: A) -> Eq<B(a), Pi_f(w, A, B, f, a), Pi_f(w, A, B, g, a)>:
  ?TODO

# premises: TEq_refl TEq_rec
def Eq_mp(+w: W, -P: Data, -Q: Data, +h: TEq<P, Q>, +p: P) -> Q:
  ?TODO


# Order
# -----

type N is Data:

def N_zero(w: W) -> N:
  match w:
    case W.more{v}:
      N_zero(v)

def N_succ(w: W, -n: N) -> N:
  match w:
    case W.more{v}:
      N_succ(v, n)

def N_rec(w: W, -motive: N -> Data, -zero: motive(N_zero(w)), -succ: @n:N -> motive(n) -> motive(N_succ(w, n)), -t: N) -> motive(t):
  match w:
    case W.more{v}:
      N_rec(v, motive, zero, succ, t)

type Le<-n: N, -m: N> is Data:

def Le_refl(w: W, -n: N) -> Le<n, n>:
  match w:
    case W.more{v}:
      Le_refl(v, n)

def Le_step(w: W, -n: N, -m: N, -h: Le<n, m>) -> Le<n, N_succ(w, m)>:
  match w:
    case W.more{v}:
      Le_step(v, n, m, h)

def Le_rec(w: W, -n: N, -motive: @a:N -> Le<n, a> -> Data, -refl: motive(n, Le_refl(w, n)), -step: @m:N -> @a:Le<n, m> -> motive(m, a) -> motive(N_succ(w, m), Le_step(w, n, m, a)), -a1: N, -t: Le<n, a1>) -> motive(a1, t):
  match w:
    case W.more{v}:
      Le_rec(v, n, motive, refl, step, a1, t)

# premises: N_zero N_succ N_rec Le_refl Le_step Le_rec
def Nat_zero_le(+w: W, +n: N) -> Le<N_zero(w), n>:
  ?TODO

# premises: N_zero N_succ N_rec Le_refl Le_step Le_rec
def Nat_succ_le_succ(+w: W, +n: N, +m: N, +h: Le<n, m>) -> Le<N_succ(w, n), N_succ(w, m)>:
  ?TODO

# premises: N_zero N_succ N_rec Le_refl Le_step Le_rec
def Nat_le_trans(+w: W, +n: N, +m: N, +k: N, +hnm: Le<n, m>, +hmk: Le<m, k>) -> Le<n, k>:
  ?TODO

type And<-A: Data, -B: Data> is Data:

def And_mk(w: W, -A: Data, -B: Data, -a: A, -b: B) -> And<A, B>:
  match w:
    case W.more{v}:
      And_mk(v, A, B, a, b)

def And_left(w: W, -A: Data, -B: Data, -self: And<A, B>) -> A:
  match w:
    case W.more{v}:
      And_left(v, A, B, self)

def And_right(w: W, -A: Data, -B: Data, -self: And<A, B>) -> B:
  match w:
    case W.more{v}:
      And_right(v, A, B, self)

type L is Data:

type Lle<-a: L, -b: L> is Data:

def sSup(w: W, -set: L -> Data) -> L:
  match w:
    case W.more{v}:
      sSup(v, set)

def inf(w: W, -a: L, -b: L) -> L:
  match w:
    case W.more{v}:
      inf(v, a, b)

def le_sSup(w: W, -s: L -> Data, -a: L, -h: s(a)) -> Lle<a, sSup(w, s)>:
  match w:
    case W.more{v}:
      le_sSup(v, s, a, h)

def sSup_le(w: W, -s: L -> Data, -a: L, -h: @b:L -> s(b) -> Lle<b, a>) -> Lle<sSup(w, s), a>:
  match w:
    case W.more{v}:
      sSup_le(v, s, a, h)

def le_inf(w: W, -a: L, -b: L, -c: L, -hab: Lle<a, b>, -hac: Lle<a, c>) -> Lle<a, inf(w, b, c)>:
  match w:
    case W.more{v}:
      le_inf(v, a, b, c, hab, hac)

# premises: And_mk And_left And_right sSup inf le_sSup sSup_le le_inf
def sSup_inter_le(+w: W, -s: L -> Data, -t: L -> Data) -> Lle<sSup(w, x => And<s(x), t(x)>), inf(w, sSup(w, s), sSup(w, t))>:
  ?TODO


# Logic
# -----

type Iff<-A: Data, -B: Data> is Data:

def Iff_mk(w: W, -A: Data, -B: Data, -mp: A -> B, -mpr: B -> A) -> Iff<A, B>:
  match w:
    case W.more{v}:
      Iff_mk(v, A, B, mp, mpr)

# premises: Iff_mk
def Iff_refl(+w: W, -A: Data) -> Iff<A, A>:
  ?TODO

type Disj<-A: Data, -B: Data> is Data:

def Or_inl(w: W, -A: Data, -B: Data, -l: A) -> Disj<A, B>:
  match w:
    case W.more{v}:
      Or_inl(v, A, B, l)

def Or_inr(w: W, -A: Data, -B: Data, -r: B) -> Disj<A, B>:
  match w:
    case W.more{v}:
      Or_inr(v, A, B, r)

def Or_rec(w: W, -A: Data, -B: Data, -motive: Disj<A, B> -> Data, -inl: @h:A -> motive(Or_inl(w, A, B, h)), -inr: @h:B -> motive(Or_inr(w, A, B, h)), -t: Disj<A, B>) -> motive(t):
  match w:
    case W.more{v}:
      Or_rec(v, A, B, motive, inl, inr, t)

# premises: Or_inl Or_inr Or_rec
def Or_elim(+w: W, -A: Data, -B: Data, -C: Data, +hab: Disj<A, B>, hac: A -> C, hbc: B -> C) -> C:
  ?TODO

type Fls is Data:

def Fls_rec(w: W, -motive: Fls -> Data, -t: Fls) -> motive(t):
  match w:
    case W.more{v}:
      Fls_rec(v, motive, t)

# premises: Fls_rec
def False_elim(+w: W, -C: Data, +h: Fls) -> C:
  ?TODO

def contr(w: W, -p: Data, -nnp: (p -> Fls) -> Fls) -> p:
  match w:
    case W.more{v}:
      contr(v, p, nnp)

# premises: contr
def peirce(+w: W, -a: Data, -b: Data, aba: (a -> b) -> a) -> a:
  ?TODO

type PUnit is Data:

def PUnit_unit(w: W) -> PUnit:
  match w:
    case W.more{v}:
      PUnit_unit(v)

def PUnit_rec(w: W, -motive: PUnit -> Data, -unit: motive(PUnit_unit(w)), -t: PUnit) -> motive(t):
  match w:
    case W.more{v}:
      PUnit_rec(v, motive, unit, t)

# premises: Eq_refl Eq_rec PUnit_unit PUnit_rec
def PUnit_ext(+w: W, +x: PUnit, +y: PUnit) -> Eq<PUnit, x, y>:
  ?TODO

type Ex<-A: Data, -p: A -> Data> is Data:

def Ex_intro(w: W, -A: Data, -p: A -> Data, -x: A, -h: p(x)) -> Ex<A, p>:
  match w:
    case W.more{v}:
      Ex_intro(v, A, p, x, h)

def Ex_rec(w: W, -A: Data, -p: A -> Data, -motive: Ex<A, p> -> Data, -intro: @x:A -> @h:p(x) -> motive(Ex_intro(w, A, p, x, h)), -t: Ex<A, p>) -> motive(t):
  match w:
    case W.more{v}:
      Ex_rec(v, A, p, motive, intro, t)

# premises: Ex_intro Ex_rec
def Exists_imp(+w: W, -A: Data, -p: A -> Data, -q: A -> Data, f: @a:A -> p(a) -> q(a), +h: Ex<A, p>) -> Ex<A, q>:
  ?TODO


# Sets
# ----

# premises: 
def powerset_mono(-A: Data, -Goal: Data, -s: A -> Data, -t: A -> Data, mono: ((@-x:(A -> Data) -> (@a:A -> x(a) -> s(a)) -> @a:A -> x(a) -> t(a)) -> @a:A -> s(a) -> t(a)) -> ((@a:A -> s(a) -> t(a)) -> @-x:(A -> Data) -> (@a:A -> x(a) -> s(a)) -> @a:A -> x(a) -> t(a)) -> Goal) -> Goal:
  ?TODO

type CA is Data:

type Cf<-a: CA, -b: CA> is Data:

type CNot<-x: Data> is Data:

type CGoal is Data:

def f_inv(w: W, -q: CA -> Data) -> CA:
  match w:
    case W.more{v}:
      f_inv(v, q)

def f_surj(w: W, -q: CA -> Data, -x: CA) -> TEq<Cf<f_inv(w, q), x>, q(x)>:
  match w:
    case W.more{v}:
      f_surj(v, q, x)

def A_ne_Not_A(w: W, -A: Data, -h: TEq<A, CNot<A>>) -> CGoal:
  match w:
    case W.more{v}:
      A_ne_Not_A(v, A, h)

# premises: f_inv f_surj A_ne_Not_A
def Cantor(+w: W) -> CGoal:
  ?TODO


# Relations
# ---------

type TransGen<-A: Data, -r: A -> A -> Data, -a: A, -b: A> is Data:

type ReflGen<-A: Data, -r: A -> A -> Data, -a: A, -b: A> is Data:

type ReflTransGen<-A: Data, -r: A -> A -> Data, -a: A, -b: A> is Data:

type EqvGen<-A: Data, -r: A -> A -> Data, -a: A, -b: A> is Data:

def TransGen_single(w: W, -A: Data, -r: A -> A -> Data, -a: A, -b: A, -h: r(a, b)) -> TransGen<A, r, a, b>:
  match w:
    case W.more{v}:
      TransGen_single(v, A, r, a, b, h)

def TransGen_tail(w: W, -A: Data, -r: A -> A -> Data, -a: A, -b: A, -c: A, -hab: TransGen<A, r, a, b>, -hbc: r(b, c)) -> TransGen<A, r, a, c>:
  match w:
    case W.more{v}:
      TransGen_tail(v, A, r, a, b, c, hab, hbc)

def TransGen_rec(w: W, -A: Data, -r: A -> A -> Data, -a: A, -motive: @a1:A -> TransGen<A, r, a, a1> -> Data, -single: @b:A -> @h:r(a, b) -> motive(b, TransGen_single(w, A, r, a, b, h)), -tail: @b:A -> @c:A -> @hab:TransGen<A, r, a, b> -> @hbc:r(b, c) -> motive(b, hab) -> motive(c, TransGen_tail(w, A, r, a, b, c, hab, hbc)), -a2: A, -t: TransGen<A, r, a, a2>) -> motive(a2, t):
  match w:
    case W.more{v}:
      TransGen_rec(v, A, r, a, motive, single, tail, a2, t)

def TransGen_head(w: W, -A: Data, -r: A -> A -> Data, -a: A, -b: A, -c: A, -hab: r(a, b), -hbc: TransGen<A, r, b, c>) -> TransGen<A, r, a, c>:
  match w:
    case W.more{v}:
      TransGen_head(v, A, r, a, b, c, hab, hbc)

def ReflGen_refl(w: W, -A: Data, -r: A -> A -> Data, -a: A) -> ReflGen<A, r, a, a>:
  match w:
    case W.more{v}:
      ReflGen_refl(v, A, r, a)

def ReflGen_single(w: W, -A: Data, -r: A -> A -> Data, -a: A, -b: A, -h: r(a, b)) -> ReflGen<A, r, a, b>:
  match w:
    case W.more{v}:
      ReflGen_single(v, A, r, a, b, h)

def ReflGen_rec(w: W, -A: Data, -r: A -> A -> Data, -a: A, -motive: @a1:A -> ReflGen<A, r, a, a1> -> Data, -refl: motive(a, ReflGen_refl(w, A, r, a)), -single: @b:A -> @h:r(a, b) -> motive(b, ReflGen_single(w, A, r, a, b, h)), -a2: A, -t: ReflGen<A, r, a, a2>) -> motive(a2, t):
  match w:
    case W.more{v}:
      ReflGen_rec(v, A, r, a, motive, refl, single, a2, t)

def ReflTransGen_refl(w: W, -A: Data, -r: A -> A -> Data, -a: A) -> ReflTransGen<A, r, a, a>:
  match w:
    case W.more{v}:
      ReflTransGen_refl(v, A, r, a)

def ReflTransGen_tail(w: W, -A: Data, -r: A -> A -> Data, -a: A, -b: A, -c: A, -hab: ReflTransGen<A, r, a, b>, -hbc: r(b, c)) -> ReflTransGen<A, r, a, c>:
  match w:
    case W.more{v}:
      ReflTransGen_tail(v, A, r, a, b, c, hab, hbc)

def ReflTransGen_rec(w: W, -A: Data, -r: A -> A -> Data, -a: A, -motive: @a1:A -> ReflTransGen<A, r, a, a1> -> Data, -refl: motive(a, ReflTransGen_refl(w, A, r, a)), -tail: @b:A -> @c:A -> @hab:ReflTransGen<A, r, a, b> -> @hbc:r(b, c) -> motive(b, hab) -> motive(c, ReflTransGen_tail(w, A, r, a, b, c, hab, hbc)), -a2: A, -t: ReflTransGen<A, r, a, a2>) -> motive(a2, t):
  match w:
    case W.more{v}:
      ReflTransGen_rec(v, A, r, a, motive, refl, tail, a2, t)

def EqvGen_rel(w: W, -A: Data, -r: A -> A -> Data, -x: A, -y: A, -h: r(x, y)) -> EqvGen<A, r, x, y>:
  match w:
    case W.more{v}:
      EqvGen_rel(v, A, r, x, y, h)

def EqvGen_refl(w: W, -A: Data, -r: A -> A -> Data, -x: A) -> EqvGen<A, r, x, x>:
  match w:
    case W.more{v}:
      EqvGen_refl(v, A, r, x)

def EqvGen_symm(w: W, -A: Data, -r: A -> A -> Data, -x: A, -y: A, -h: EqvGen<A, r, x, y>) -> EqvGen<A, r, y, x>:
  match w:
    case W.more{v}:
      EqvGen_symm(v, A, r, x, y, h)

def EqvGen_trans(w: W, -A: Data, -r: A -> A -> Data, -x: A, -y: A, -z: A, -hxy: EqvGen<A, r, x, y>, -hyz: EqvGen<A, r, y, z>) -> EqvGen<A, r, x, z>:
  match w:
    case W.more{v}:
      EqvGen_trans(v, A, r, x, y, z, hxy, hyz)

def EqvGen_rec(w: W, -A: Data, -r: A -> A -> Data, -motive: @a:A -> @b:A -> EqvGen<A, r, a, b> -> Data, -rel: @x:A -> @y:A -> @h:r(x, y) -> motive(x, y, EqvGen_rel(w, A, r, x, y, h)), -refl: @x:A -> motive(x, x, EqvGen_refl(w, A, r, x)), -symm: @x:A -> @y:A -> @h:EqvGen<A, r, x, y> -> motive(x, y, h) -> motive(y, x, EqvGen_symm(w, A, r, x, y, h)), -trans: @x:A -> @y:A -> @z:A -> @hxy:EqvGen<A, r, x, y> -> @hyz:EqvGen<A, r, y, z> -> motive(x, y, hxy) -> motive(y, z, hyz) -> motive(x, z, EqvGen_trans(w, A, r, x, y, z, hxy, hyz)), -a1: A, -a2: A, -t: EqvGen<A, r, a1, a2>) -> motive(a1, a2, t):
  match w:
    case W.more{v}:
      EqvGen_rec(v, A, r, motive, rel, refl, symm, trans, a1, a2, t)

# premises: TransGen_single TransGen_tail TransGen_rec
def Relation_TransGen_trans(+w: W, -A: Data, -r: A -> A -> Data, +a: A, +b: A, +c: A, +hab: TransGen<A, r, a, b>, +hbc: TransGen<A, r, b, c>) -> TransGen<A, r, a, c>:
  ?TODO

# premises: ReflGen_refl ReflGen_single ReflGen_rec ReflTransGen_refl ReflTransGen_tail ReflTransGen_rec
def ReflGen_to_reflTransGen(+w: W, -A: Data, -r: A -> A -> Data, +a: A, +b: A, +h: ReflGen<A, r, a, b>) -> ReflTransGen<A, r, a, b>:
  ?TODO

# premises: ReflGen_refl ReflGen_single ReflGen_rec
def ReflGen_mono(+w: W, -A: Data, -r: A -> A -> Data, -p: A -> A -> Data, hp: @a:A -> @b:A -> r(a, b) -> p(a, b), +a: A, +b: A, +h: ReflGen<A, r, a, b>) -> ReflGen<A, p, a, b>:
  ?TODO

# premises: ReflTransGen_refl ReflTransGen_tail ReflTransGen_rec
def ReflTransGen_trans(+w: W, -A: Data, -r: A -> A -> Data, +a: A, +b: A, +c: A, +hab: ReflTransGen<A, r, a, b>, +hbc: ReflTransGen<A, r, b, c>) -> ReflTransGen<A, r, a, c>:
  ?TODO

# premises: ReflTransGen_refl ReflTransGen_tail ReflTransGen_rec
def ReflTransGen_head(+w: W, -A: Data, -r: A -> A -> Data, +a: A, +b: A, +c: A, +hab: r(a, b), +hbc: ReflTransGen<A, r, b, c>) -> ReflTransGen<A, r, a, c>:
  ?TODO

# premises: ReflTransGen_refl ReflTransGen_tail ReflTransGen_rec ReflTransGen_head
def ReflTransGen_symmetric(+w: W, -A: Data, -r: A -> A -> Data, h: @a:A -> @b:A -> r(a, b) -> r(b, a), +a: A, +b: A, +hab: ReflTransGen<A, r, a, b>) -> ReflTransGen<A, r, b, a>:
  ?TODO

# premises: TransGen_single TransGen_tail TransGen_rec ReflTransGen_refl ReflTransGen_tail ReflTransGen_rec
def TransGen_to_reflTransGen(+w: W, -A: Data, -r: A -> A -> Data, +a: A, +b: A, +hab: TransGen<A, r, a, b>) -> ReflTransGen<A, r, a, b>:
  ?TODO

# premises: TransGen_single TransGen_tail TransGen_rec ReflTransGen_refl ReflTransGen_tail ReflTransGen_rec
def TransGen_trans_left(+w: W, -A: Data, -r: A -> A -> Data, +a: A, +b: A, +c: A, +hab: TransGen<A, r, a, b>, +hbc: ReflTransGen<A, r, b, c>) -> TransGen<A, r, a, c>:
  ?TODO

# premises: TransGen_single TransGen_tail TransGen_rec
def TransGen_to_self(+w: W, -A: Data, -r: A -> A -> Data, trans: @a:A -> @b:A -> @c:A -> r(a, b) -> r(b, c) -> r(a, c), +a: A, +b: A, +h: TransGen<A, r, a, b>) -> r(a, b):
  ?TODO

# premises: TransGen_single TransGen_tail TransGen_rec
def TransGen_lift(+w: W, -A: Data, -B: Data, -r: A -> A -> Data, -p: B -> B -> Data, +a: A, +b: A, f: A -> B, h: @a:A -> @b:A -> r(a, b) -> p(f(a), f(b)), +hab: TransGen<A, r, a, b>) -> TransGen<B, p, f(a), f(b)>:
  ?TODO

# premises: TransGen_single TransGen_tail TransGen_rec TransGen_head
def TransGen_swap(+w: W, -A: Data, -r: A -> A -> Data, +a: A, +b: A, +h: TransGen<A, r, b, a>) -> TransGen<A, x => y => r(y, x), a, b>:
  ?TODO

# premises: ReflTransGen_refl ReflTransGen_tail ReflTransGen_rec ReflTransGen_head
def ReflTransGen_swap(+w: W, -A: Data, -r: A -> A -> Data, +a: A, +b: A, +h: ReflTransGen<A, r, b, a>) -> ReflTransGen<A, x => y => r(y, x), a, b>:
  ?TODO

# premises: EqvGen_rel EqvGen_refl EqvGen_symm EqvGen_trans EqvGen_rec
def EqvGen_mono(+w: W, -A: Data, -r: A -> A -> Data, -p: A -> A -> Data, hrp: @a:A -> @b:A -> r(a, b) -> p(a, b), +a: A, +b: A, +h: EqvGen<A, r, a, b>) -> EqvGen<A, p, a, b>:
  ?TODO
