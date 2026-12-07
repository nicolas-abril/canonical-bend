# Equations proved by rewriting, with no search: a hypothesis used as a
# rewrite rule, an induction whose step is the lemmas above and the induction
# hypothesis, and sums rearranged by commutativity and associativity.

def add_zero(+n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, add_zero(p))

def add_succ(+a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 1n+b), 1n+Nat.add(p, b), add_succ(p, b))

def by_hypothesis(+x: Nat, +y: Nat, +h: {y == Nat.add(x, 2n) : Nat}) -> {Nat.mul(y, 3n) == Nat.mul(Nat.add(x, 2n), 3n) : Nat}:
  ?TODO

def add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  ?TODO

def add_assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  ?TODO

def add_left_comm(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  ?TODO

def shuffle(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: Nat) -> {Nat.add(Nat.add(e, Nat.add(c, a)), Nat.add(d, b)) == Nat.add(Nat.add(Nat.add(Nat.add(a, b), c), d), e) : Nat}:
  ?TODO
