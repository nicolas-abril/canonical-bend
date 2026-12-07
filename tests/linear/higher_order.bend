# A function taking a function: the binder of the lambda passed to k is
# counted like any other variable.
# The example below has no solution, so every term found is checked.

def pick(-x: Nat, y: Nat) -> Nat:
  y

def both(+x: Nat) -> Nat:
  Nat.add(x, x)

def f(k: (Nat -> Nat) -> Nat, x: Nat, y: Nat) -> Nat:
  ?TODO

def f_spec() -> {f(f => f(0n), 1n, 2n) == 999n : Nat}:
  {==}
