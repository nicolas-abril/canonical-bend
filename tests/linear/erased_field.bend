# A constructor with an erased field: g admits no use that counts, and each
# recursive call consumes the subtree it is given.
# The example below has no solution, so every term found is checked.

def pick(-x: Nat, y: Nat) -> Nat:
  y

def both(+x: Nat) -> Nat:
  Nat.add(x, x)

type Tree is Data:
  Leaf{}
  Node{left: Tree, -tag: Nat, right: Tree}

def f(t: Tree, +k: Nat) -> Nat:
  match t:
    case Leaf{}:
      k
    case Node{l, g, r}:
      ?TODO

def f_spec() -> {f(Node{Node{Leaf{}, 0n, Leaf{}}, 1n, Leaf{}}, 1n) == 999n : Nat}:
  {==}
