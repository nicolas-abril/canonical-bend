# A def stated as a law, with its hole where an expression goes.

law add_zero_sym:
  for n: Nat
  {n == Nat.add(n, 0n) : Nat}

def add_zero(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, add_zero(p))

def add_zero_sym(n):
  Equal.sym(Nat, Nat.add(n, 0n), n, ?TODO)
