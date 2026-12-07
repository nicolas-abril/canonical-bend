# Holes that are not a def's whole body: one case of a match the user wrote,
# and one argument of a call.

def add_zero(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      ?TODO

def chain(a: Nat, b: Nat, c: Nat, h1: {a == b : Nat}, h2: {b == c : Nat}) -> {a == c : Nat}:
  Equal.trans(Nat, a, b, c, h1, ?TODO)
