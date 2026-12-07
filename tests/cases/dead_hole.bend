# A hole in an erased position (an endpoint passed to Equal.cong): uses do
# not count there, so the term may name p although the proof beside it
# already consumes p.

def add_zero(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, ?TODO, p, add_zero(p))
