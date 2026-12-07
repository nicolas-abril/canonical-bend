# Inside a match: the recursive call f(p, ..) consumes p.
# The example below has no solution, so every term found is checked.

def pick(-x: Nat, y: Nat) -> Nat:
  y

def both(+x: Nat) -> Nat:
  Nat.add(x, x)

def f(a: Nat, b: Nat) -> Nat:
  match a:
    case 0n:
      b
    case 1n+p:
      ?TODO

def f_spec() -> {f(2n, 1n) == 999n : Nat}:
  {==}
