# A list, a function and a number, all linear.
# The example below has no solution, so every term found is checked.

def pick(-x: Nat, y: Nat) -> Nat:
  y

def both(+x: Nat) -> Nat:
  Nat.add(x, x)

def f(xs: List<&2, Nat>, h: Nat -> Nat, n: Nat) -> List<&2, Nat>:
  ?TODO

def f_spec() -> {List.length(&2, Nat, f([], x => x, 0n)) == 999n : Nat}:
  {==}
