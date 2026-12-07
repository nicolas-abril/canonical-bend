# Linear variables and a linear function: each may be used once.
# The example below has no solution, so every term found is checked.

def pick(-x: Nat, y: Nat) -> Nat:
  y

def both(+x: Nat) -> Nat:
  Nat.add(x, x)

def f(a: Nat, b: Nat, g: Nat -> Nat -> Nat) -> Nat:
  ?TODO

def f_spec() -> {f(1n, 2n, x => y => x) == 999n : Nat}:
  {==}
