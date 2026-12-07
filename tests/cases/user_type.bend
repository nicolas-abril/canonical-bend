# A datatype and functions of the file itself: a program from three examples
# (it needs Nat.add, which nothing above the hole names: --premise Nat.add),
# and a proof by induction with two hypotheses.

type Tree is Data:
  Leaf{}
  Node{left: Tree, right: Tree}

def mirror(t: Tree) -> Tree:
  match t:
    case Leaf{}:
      Leaf{}
    case Node{l, r}:
      Node{mirror(r), mirror(l)}

def size(t: Tree) -> Nat:
  ?TODO

def size_leaf() -> {size(Leaf{}) == 1n : Nat}:
  {==}

def size_left() -> {size(Node{Node{Leaf{}, Leaf{}}, Leaf{}}) == 5n : Nat}:
  {==}

def size_right() -> {size(Node{Leaf{}, Node{Leaf{}, Node{Leaf{}, Leaf{}}}}) == 7n : Nat}:
  {==}

def mirror_mirror(t: Tree) -> {mirror(mirror(t)) == t : Tree}:
  ?TODO
