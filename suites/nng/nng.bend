# The Natural Number Game, as upstream Canonical's results suite states it
# (Canonical/lean/Results/NNG-Canonical.lean), in Bend 2.
#
# Every problem is a def whose body is one hole. Above it:
#   # lean: what the Lean file does with it (the `canonical` call, or sorry)
#   # premises: the defs the search may use besides those the goal names
#               (the Lean call's premise list, under the names of this file)
#
# The arithmetic is Lean's, not Base's: add, mul and pow recurse on their
# second argument, so the same lemmas need induction as in Lean (zero_add
# does, add_zero does not). Every parameter is `+`, Lean not counting uses,
# but the hypotheses that are functions or sums (an implication, an Or):
# bend2 admits many uses of data only. Le is data: a pair of a number and an
# equation about it (Sigma at the level of data, not Base's Exists, whose
# pair is used once, so that a witness taken from a hypothesis could not go
# both into the new witness and into the lemma that proves it right).
#
# What has no Lean twin here, and what changed:
# - a hypothesis `P → Q` in a statement is a parameter of the def;
# - `a ≠ b` is `{a == b : Nat} -> Empty`; a goal `a ≠ b` takes the equation as
#   its last parameter and answers Empty;
# - `a ≤ b` is the game's own `∃ c, b = a + c` (Le below), not Lean's
#   inductive Nat.le, so Nat.le.dest and Nat.le.intro are not premises;
#   le_trans, which Lean's Nat.le proves with no arithmetic, has add_assoc
#   as a premise: the two witnesses are added;
# - Lean's axioms pred and is_zero are functions here, and their axioms
#   pred_succ, is_zero_zero and is_zero_succ are proved;
# - Nat.succ.inj and Nat.zero_ne_add_one are succ_inj and zero_ne_succ;
# - the structure `If`, a device of the Lean tactic, has no use here;
# - mul_eq_zero drops Classical.byContradiction: Bend has no such axiom.

# Definitions
# -----------

def add(a: Nat, b: Nat) -> Nat:
  match b:
    case 0n:
      a
    case 1n+p:
      1n+add(a, p)

def mul(+a: Nat, b: Nat) -> Nat:
  match b:
    case 0n:
      0n
    case 1n+p:
      add(mul(a, p), a)

def pow(+a: Nat, b: Nat) -> Nat:
  match b:
    case 0n:
      1n
    case 1n+p:
      mul(pow(a, p), a)

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def is_zero(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Empty

def Le(a: Nat, b: Nat) -> Data:
  Sigma<&2, &2, Nat, c => {b == add(a, c) : Nat}>

def pred_succ(+n: Nat) -> {pred(1n+n) == n : Nat}:
  {==}

def is_zero_zero() -> {is_zero(0n) == Unit : Type}:
  {==}

def is_zero_succ(+n: Nat) -> {is_zero(1n+n) == Empty : Type}:
  {==}

def succ_inj(+a: Nat, +b: Nat, +e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, pred, 1n+a, 1n+b, e)

def zero_ne_succ(+n: Nat, +e: {0n == 1n+n : Nat}) -> Empty:
  %e : is_zero(_)
  Unit{}

# Tutorial world
# --------------

# lean: canonical
# premises:
def tutorial_1(+x: Nat, +q: Nat) -> {add(mul(37n, x), q) == add(mul(37n, x), q) : Nat}:
  ?TODO

# lean: canonical
# premises:
def tutorial_2(+x: Nat, +y: Nat, +h: {y == add(x, 7n) : Nat}) -> {mul(2n, y) == mul(2n, add(x, 7n)) : Nat}:
  ?TODO

# lean: canonical
# premises:
def tutorial_3() -> {2n == 1n+(1n+0n) : Nat}:
  ?TODO

# lean: canonical
# premises:
def tutorial_4(+a: Nat, +b: Nat, +c: Nat) -> {add(add(a, add(b, 0n)), add(c, 0n)) == add(add(a, b), c) : Nat}:
  ?TODO

# lean: canonical
# premises:
def tutorial_5(+n: Nat) -> {1n+n == add(n, 1n) : Nat}:
  ?TODO

# lean: canonical
# premises:
def tutorial_6() -> {add(2n, 2n) == 4n : Nat}:
  ?TODO

# Addition world
# --------------

# lean: canonical
# premises:
def zero_add(+n: Nat) -> {add(0n, n) == n : Nat}:
  ?TODO

# lean: canonical
# premises:
def succ_add(+a: Nat, +b: Nat) -> {add(1n+a, b) == 1n+add(a, b) : Nat}:
  ?TODO

# lean: canonical [zero_add, succ_add]
# premises: zero_add succ_add
def add_comm(+a: Nat, +b: Nat) -> {add(a, b) == add(b, a) : Nat}:
  ?TODO

# lean: canonical
# premises:
def add_assoc(+a: Nat, +b: Nat, +c: Nat) -> {add(add(a, b), c) == add(a, add(b, c)) : Nat}:
  ?TODO

# lean: canonical [add_comm, add_assoc]
# premises: add_comm add_assoc
def add_right_comm(+a: Nat, +b: Nat, +c: Nat) -> {add(add(a, b), c) == add(add(a, c), b) : Nat}:
  ?TODO

# Implication world
# -----------------

# lean: canonical
# premises:
def implication_1(+x: Nat, +y: Nat, +z: Nat, +h1: {add(x, y) == 37n : Nat}, +h2: {add(mul(3n, x), z) == 42n : Nat}) -> {add(x, y) == 37n : Nat}:
  ?TODO

# lean: canonical [zero_add]
# premises: zero_add
def implication_2(+x: Nat, +y: Nat, +h: {add(0n, x) == add(add(0n, y), 2n) : Nat}) -> {x == add(y, 2n) : Nat}:
  ?TODO

# lean: canonical
# premises:
def implication_3(+x: Nat, +y: Nat, +h1: {x == 37n : Nat}, h2: {x == 37n : Nat} -> {y == 42n : Nat}) -> {y == 42n : Nat}:
  ?TODO

# lean: canonical [Nat.succ.inj]
# premises: succ_inj
def implication_4(+x: Nat, +h: {add(x, 1n) == 4n : Nat}) -> {x == 3n : Nat}:
  ?TODO

# lean: canonical
# premises:
def implication_5(+x: Nat, +h: {x == 37n : Nat}) -> {x == 37n : Nat}:
  ?TODO

# lean: canonical [Nat.succ.inj]
# premises: succ_inj
def implication_6(+x: Nat, +y: Nat, +h: {add(x, 1n) == add(y, 1n) : Nat}) -> {x == y : Nat}:
  ?TODO

# lean: canonical
# premises:
def implication_7(+x: Nat, +y: Nat, +h1: {x == y : Nat}, h2: {x == y : Nat} -> Empty) -> Empty:
  ?TODO

# lean: canonical [Nat.zero_ne_add_one]
# premises: zero_ne_succ
def implication_8(+e: {0n == 1n : Nat}) -> Empty:
  ?TODO

# lean: canonical [Nat.zero_ne_add_one]
# premises: zero_ne_succ
def implication_9(+e: {1n == 0n : Nat}) -> Empty:
  ?TODO

# lean: canonical [Nat.succ.inj, Nat.zero_ne_add_one]
# premises: succ_inj zero_ne_succ
def implication_10(+e: {add(2n, 2n) == 5n : Nat}) -> Empty:
  ?TODO

# Multiplication world
# --------------------

# lean: canonical [zero_add]
# premises: zero_add
def mul_one(+m: Nat) -> {mul(m, 1n) == m : Nat}:
  ?TODO

# lean: canonical
# premises:
def zero_mul(+m: Nat) -> {mul(0n, m) == 0n : Nat}:
  ?TODO

# lean: canonical [add_right_comm]
# premises: add_right_comm
def succ_mul(+a: Nat, +b: Nat) -> {mul(1n+a, b) == add(mul(a, b), b) : Nat}:
  ?TODO

# lean: canonical [zero_mul, succ_mul]
# premises: zero_mul succ_mul
def mul_comm(+a: Nat, +b: Nat) -> {mul(a, b) == mul(b, a) : Nat}:
  ?TODO

# lean: canonical [mul_comm, mul_one]
# premises: mul_comm mul_one
def one_mul(+m: Nat) -> {mul(1n, m) == m : Nat}:
  ?TODO

# lean: canonical [succ_mul, one_mul]
# premises: succ_mul one_mul
def two_mul(+m: Nat) -> {mul(2n, m) == add(m, m) : Nat}:
  ?TODO

# lean: canonical [add_assoc]
# premises: add_assoc
def mul_add(+a: Nat, +b: Nat, +c: Nat) -> {mul(a, add(b, c)) == add(mul(a, b), mul(a, c)) : Nat}:
  ?TODO

# lean: canonical -simp [mul_add, mul_comm]
# premises: mul_add mul_comm
def add_mul(+a: Nat, +b: Nat, +c: Nat) -> {mul(add(a, b), c) == add(mul(a, c), mul(b, c)) : Nat}:
  ?TODO

# lean: canonical [mul_add]
# premises: mul_add
def mul_assoc(+a: Nat, +b: Nat, +c: Nat) -> {mul(mul(a, b), c) == mul(a, mul(b, c)) : Nat}:
  ?TODO

# Algorithm world
# ---------------

# lean: canonical [add_comm, add_assoc]
# premises: add_comm add_assoc
def add_left_comm(+a: Nat, +b: Nat, +c: Nat) -> {add(a, add(b, c)) == add(b, add(a, c)) : Nat}:
  ?TODO

# lean: canonical [add_assoc, add_left_comm, add_comm]
# premises: add_assoc add_left_comm add_comm
def algorithm_1(+a: Nat, +b: Nat, +c: Nat, +d: Nat) -> {add(add(a, b), add(c, d)) == add(add(add(a, c), d), b) : Nat}:
  ?TODO

# lean: sorry
# premises: add_assoc add_left_comm add_comm
def algorithm_2(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, +g: Nat, +h: Nat) -> {add(add(add(d, f), add(h, add(a, c))), add(add(g, e), b)) == add(add(add(add(add(add(add(a, b), c), d), e), f), g), h) : Nat}:
  ?TODO

# lean: canonical [pred_succ]
# premises: pred pred_succ
def algorithm_3(+a: Nat, +b: Nat, +h: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  ?TODO

# lean: canonical [is_zero_zero, is_zero_succ]
# premises: is_zero is_zero_zero is_zero_succ
def succ_ne_zero(+a: Nat, +e: {1n+a == 0n : Nat}) -> Empty:
  ?TODO

# lean: canonical [Nat.succ.inj]
# premises: succ_inj
def algorithm_4(+m: Nat, +n: Nat, h: {m == n : Nat} -> Empty, +e: {1n+m == 1n+n : Nat}) -> Empty:
  ?TODO

# lean: canonical -monomorphize
# premises:
def algorithm_5() -> {add(20n, 20n) == 40n : Nat}:
  ?TODO

# Advanced addition world
# -----------------------

# lean: canonical [If, Nat.succ.inj]
# premises: succ_inj
def add_right_cancel(+a: Nat, +b: Nat, +n: Nat, +h: {add(a, n) == add(b, n) : Nat}) -> {a == b : Nat}:
  ?TODO

# lean: canonical -simp [add_right_cancel, add_comm]
# premises: add_right_cancel add_comm
def add_left_cancel(+a: Nat, +b: Nat, +n: Nat, +h: {add(n, a) == add(n, b) : Nat}) -> {a == b : Nat}:
  ?TODO

# lean: canonical [zero_add, add_right_cancel]
# premises: zero_add add_right_cancel
def add_left_eq_self(+x: Nat, +y: Nat, +h: {add(x, y) == y : Nat}) -> {x == 0n : Nat}:
  ?TODO

# lean: canonical [add_left_eq_self, add_comm]
# premises: add_left_eq_self add_comm
def add_right_eq_self(+x: Nat, +y: Nat, +h: {add(x, y) == x : Nat}) -> {y == 0n : Nat}:
  ?TODO

# lean: canonical [If, succ_ne_zero]
# premises: succ_ne_zero
def add_right_eq_zero(+a: Nat, +b: Nat, +h: {add(a, b) == 0n : Nat}) -> {a == 0n : Nat}:
  ?TODO

# lean: canonical [add_right_eq_zero, add_comm]
# premises: add_right_eq_zero add_comm
def add_left_eq_zero(+a: Nat, +b: Nat, +h: {add(a, b) == 0n : Nat}) -> {b == 0n : Nat}:
  ?TODO

# Power world
# -----------

# lean: canonical
# premises:
def power_1() -> {pow(0n, 0n) == 1n : Nat}:
  ?TODO

# lean: canonical
# premises:
def power_2(+n: Nat) -> {pow(0n, 1n+n) == 0n : Nat}:
  ?TODO

# lean: canonical [one_mul]
# premises: one_mul
def pow_one(+a: Nat) -> {pow(a, 1n) == a : Nat}:
  ?TODO

# lean: sorry
# premises: mul_one
def one_pow(+n: Nat) -> {pow(1n, n) == 1n : Nat}:
  ?TODO

# lean: canonical [pow_one]
# premises: pow_one
def pow_two(+a: Nat) -> {pow(a, 2n) == mul(a, a) : Nat}:
  ?TODO

# lean: canonical [mul_one, mul_assoc]
# premises: mul_one mul_assoc
def pow_add(+a: Nat, +m: Nat, +n: Nat) -> {pow(a, add(m, n)) == mul(pow(a, m), pow(a, n)) : Nat}:
  ?TODO

# lean: sorry
# premises: mul_assoc mul_comm
def mul_pow(+a: Nat, +b: Nat, +n: Nat) -> {pow(mul(a, b), n) == mul(pow(a, n), pow(b, n)) : Nat}:
  ?TODO

# lean: canonical [pow_add]
# premises: pow_add
def pow_pow(+a: Nat, +m: Nat, +n: Nat) -> {pow(pow(a, m), n) == pow(a, mul(m, n)) : Nat}:
  ?TODO

# lean: sorry
# premises: pow_two mul_add add_mul two_mul mul_comm add_assoc add_comm
def add_sq(+a: Nat, +b: Nat) -> {pow(add(a, b), 2n) == add(add(pow(a, 2n), pow(b, 2n)), mul(mul(2n, a), b)) : Nat}:
  ?TODO

# lean: canonical [xyzzyAxiom]
# premises:
def flt(+a: Nat, +b: Nat, +c: Nat, +n: Nat, xyzzy: @A: Type -> A, +e: {add(pow(1n+a, add(n, 3n)), pow(1n+b, add(n, 3n))) == pow(1n+c, add(n, 3n)) : Nat}) -> Empty:
  ?TODO

# LEQ world
# ---------

# lean: canonical
# premises:
def le_refl(+x: Nat) -> Le(x, x):
  ?TODO

# lean: canonical
# premises:
def zero_le(+x: Nat) -> Le(0n, x):
  ?TODO

# lean: canonical
# premises:
def le_succ_self(+x: Nat) -> Le(x, 1n+x):
  ?TODO

# lean: canonical
# premises: add_assoc
def le_trans(+x: Nat, +y: Nat, +z: Nat, +hxy: Le(x, y), +hyz: Le(y, z)) -> Le(x, z):
  ?TODO

# lean: canonical [succ_ne_zero, If]
# premises: succ_ne_zero
def le_zero(+x: Nat, +hx: Le(x, 0n)) -> {x == 0n : Nat}:
  ?TODO

# lean: sorry
# premises: add_assoc add_right_eq_zero add_left_eq_self
def le_antisymm(+x: Nat, +y: Nat, +hxy: Le(x, y), +hyx: Le(y, x)) -> {x == y : Nat}:
  ?TODO

# lean: canonical
# premises:
def leq_1(+x: Nat, +y: Nat, h: Or({x == 37n : Nat}, {y == 42n : Nat})) -> Or({y == 42n : Nat}, {x == 37n : Nat}):
  ?TODO

# lean: sorry
# premises: zero_le succ_add
def le_total(+x: Nat, +y: Nat) -> Or(Le(x, y), Le(y, x)):
  ?TODO

# lean: canonical [Nat.le.dest, Nat.le.intro, Nat.succ.inj, Nat.succ_add]
# premises: succ_inj succ_add
def succ_le_succ(+x: Nat, +y: Nat, +h: Le(1n+x, 1n+y)) -> Le(x, y):
  ?TODO

# lean: sorry
# premises: le_zero succ_le_succ
def le_one(+x: Nat, +hx: Le(x, 1n)) -> Or({x == 0n : Nat}, {x == 1n : Nat}):
  ?TODO

# lean: sorry
# premises: le_one succ_le_succ
def le_two(+x: Nat, +hx: Le(x, 2n)) -> Or({x == 0n : Nat}, Or({x == 1n : Nat}, {x == 2n : Nat})):
  ?TODO

# Advanced multiplication world
# -----------------------------

# lean: canonical -simp [Nat.le.dest, Nat.le.intro, add_mul]
# premises: add_mul
def mul_le_mul_right(+a: Nat, +b: Nat, +t: Nat, +h: Le(a, b)) -> Le(mul(a, t), mul(b, t)):
  ?TODO

# lean: canonical
# premises:
def mul_left_ne_zero(+a: Nat, +b: Nat, h: {mul(a, b) == 0n : Nat} -> Empty, +e: {b == 0n : Nat}) -> Empty:
  ?TODO

# lean: canonical 10 -simp -destruct [If]
# premises:
def eq_succ_of_ne_zero(+a: Nat, ha: {a == 0n : Nat} -> Empty) -> Exists(Nat, n => {a == 1n+n : Nat}):
  ?TODO

# lean: canonical -simp [eq_succ_of_ne_zero, add_comm]
# premises: eq_succ_of_ne_zero add_comm
def one_le_of_ne_zero(+a: Nat, ha: {a == 0n : Nat} -> Empty) -> Le(1n, a):
  ?TODO

# lean: sorry
# premises: one_le_of_ne_zero mul_le_mul_right mul_left_ne_zero one_mul mul_comm
def le_mul_right(+a: Nat, +b: Nat, h: {mul(a, b) == 0n : Nat} -> Empty) -> Le(a, mul(a, b)):
  ?TODO

# lean: sorry
# premises: le_mul_right le_one mul_comm zero_mul succ_ne_zero
def mul_right_eq_one(+x: Nat, +y: Nat, +h: {mul(x, y) == 1n : Nat}) -> {x == 1n : Nat}:
  ?TODO

# lean: sorry
# premises: eq_succ_of_ne_zero succ_ne_zero
def mul_ne_zero(+a: Nat, +b: Nat, ha: {a == 0n : Nat} -> Empty, hb: {b == 0n : Nat} -> Empty, +e: {mul(a, b) == 0n : Nat}) -> Empty:
  ?TODO

# lean: canonical -simp [mul_ne_zero, Classical.byContradiction]
# premises: mul_ne_zero
def mul_eq_zero(+a: Nat, +b: Nat, +h: {mul(a, b) == 0n : Nat}) -> Or({a == 0n : Nat}, {b == 0n : Nat}):
  ?TODO

# lean: sorry
# premises: add_left_cancel mul_eq_zero succ_ne_zero
def mul_left_cancel(+a: Nat, +b: Nat, +c: Nat, ha: {a == 0n : Nat} -> Empty, +h: {mul(a, b) == mul(a, c) : Nat}) -> {b == c : Nat}:
  ?TODO

# lean: canonical [Nat.add, mul_one, mul_left_cancel]
# premises: add mul_one mul_left_cancel
def mul_right_eq_self(+a: Nat, +b: Nat, ha: {a == 0n : Nat} -> Empty, +h: {mul(a, b) == a : Nat}) -> {b == 1n : Nat}:
  ?TODO
