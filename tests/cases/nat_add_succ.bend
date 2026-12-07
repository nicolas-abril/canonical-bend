# a + (1 + b) == 1 + (a + b), by induction on a.

def add_succ(a: Nat, b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  ?TODO
