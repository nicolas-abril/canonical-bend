# A rewrite: its equation and its body count, its motive does not; pa is
# erased.
# The example below has no solution, so every term found is checked.

def pick(-x: Nat, y: Nat) -> Nat:
  y

def both(+x: Nat) -> Nat:
  Nat.add(x, x)

def f(a: Nat, e: {a == 0n : Nat}, P: Nat -> Type, -pa: P(a), q: P(0n) -> Nat) -> Nat:
  ?TODO

def f_spec() -> {f(0n, {==}, x => Nat, 0n, x => x) == 999n : Nat}:
  {==}
