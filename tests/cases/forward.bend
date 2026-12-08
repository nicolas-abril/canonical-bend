# Steps on the hypotheses, and the goal's constructor with a witness: an
# equation between different constructors closes the goal, one between two
# uses of the same constructor gives its fields, a pair is opened (a
# hypothesis, or a recursive call's result), a variable equal to a term is
# replaced in a goal that is not an equation.

type Shape is Data:
  Dot{}
  Line{n: Nat}
  Box{w: Nat, h: Nat}

def add(a: Nat, b: Nat) -> Nat:
  match b:
    case 0n:
      a
    case 1n+p:
      1n+add(a, p)

def Le(a: Nat, b: Nat) -> Data:
  Sigma<&2, &2, Nat, c => {b == add(a, c) : Nat}>

def clash(+a: Nat, +e: {Line{a} == Dot{} : Shape}) -> {a == 7n : Nat}:
  ?TODO

def fields(+a: Nat, +b: Nat, +c: Nat, +e: {Box{a, b} == Box{c, 3n} : Shape}) -> {b == 3n : Nat}:
  ?TODO

def witness(+x: Nat) -> Le(x, 2n+x):
  ?TODO

def from_zero(+x: Nat) -> Le(0n, x):
  ?TODO

def opened(+x: Nat, +y: Nat, +h: Le(x, y)) -> Le(x, 1n+y):
  ?TODO
