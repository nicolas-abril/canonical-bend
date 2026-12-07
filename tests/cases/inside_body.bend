# Holes inside a body: a case of a match (the recursive call is the
# induction hypothesis) and an argument of a call.
import Base

def add_zero(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      ?TODO

def chain(a: Nat, b: Nat, c: Nat, h1: {a == b : Nat}, h2: {c == b : Nat}) -> {a == c : Nat}:
  Equal.trans(Nat, a, b, c, h1, ?TODO)
