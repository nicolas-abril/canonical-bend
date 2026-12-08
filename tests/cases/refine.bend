# Holes the search leaves and a model's partial proof closes (--refine; the
# tests give the model's answers from refine.replies.json). The search is
# run with no match of its own (--split-depth 0), so the induction is the
# model's to write: bend2 checks its term, and the search fills the cases.
# The second statement needs lemmas the file does not have: its partial
# proof stays partial.

def add(a: Nat, b: Nat) -> Nat:
  match a:
    case 0n:
      b
    case 1n+p:
      1n+add(p, b)

def mul(a: Nat, +b: Nat) -> Nat:
  match a:
    case 0n:
      0n
    case 1n+p:
      add(b, mul(p, b))

def add_zero(+x: Nat) -> {add(x, 0n) == x : Nat}:
  ?TODO

def mul_comm(+a: Nat, +b: Nat) -> {mul(a, b) == mul(b, a) : Nat}:
  ?TODO
