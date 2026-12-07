# bend2 counts uses: a parameter is consumed once unless it is declared +.
# The proof here passes n to add_zero twice, so n is +n.

def add_zero(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, add_zero(p))

def add_zero_zero(+n: Nat, m: Nat, h: {m == Nat.add(Nat.add(n, 0n), 0n) : Nat}) -> {m == n : Nat}:
  ?TODO
