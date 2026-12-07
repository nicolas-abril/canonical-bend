# One erased parameter (no use that counts) and one + parameter (any number).
# The example below has no solution, so every term found is checked.

def pick(-x: Nat, y: Nat) -> Nat:
  y

def both(+x: Nat) -> Nat:
  Nat.add(x, x)

def f(a: Nat, -b: Nat, +c: Nat, g: Nat -> Nat) -> Nat:
  ?TODO

def f_spec() -> {f(1n, 2n, 3n, x => x) == 999n : Nat}:
  {==}
