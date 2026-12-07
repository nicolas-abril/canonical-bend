# Terms with no form in Canonical's IR (an equation between functions) are
# kept whole, as constants with the type of their position: a hypothesis
# still matches the goal, and a lemma still takes them. A polymorphic
# function applied past its arity is evaluated one step first.

import Base

law fun_same:
  for f: Nat -> Nat
  for g: Nat -> Nat
  for e: {f == g : Nat -> Nat}
  {f == g : Nat -> Nat}

def fun_same(f, g, e):
  ?TODO

law fun_through:
  for f: Nat -> Nat
  for g: Nat -> Nat
  for P: Type
  for e: {P == {f == g : Nat -> Nat} : Type}
  {{f == g : Nat -> Nat} == P : Type}

def fun_through(f, g, P, e):
  ?TODO

def idf(-A: Type, x: A) -> A:
  x

law past_arity:
  for f: Nat -> Nat
  for x: Nat
  for e: {f(x) == 0n : Nat}
  {0n == idf(Nat -> Nat, f)(x) : Nat}

def past_arity(f, x, e):
  ?TODO
