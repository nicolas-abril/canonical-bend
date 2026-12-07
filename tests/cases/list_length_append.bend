# Induction on a List; the step needs congruence under 1n+_.
import Base

def length_append(xs: List<&2, Nat>, ys: List<&2, Nat>) -> {List.length(&2, Nat, List.append(&2, Nat, xs, ys)) == Nat.add(List.length(&2, Nat, xs), List.length(&2, Nat, ys)) : Nat}:
  ?TODO
