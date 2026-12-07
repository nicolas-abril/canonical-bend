# The imported file's hole is filled first; this hole uses its lemma.
import Base
import ./dep/lemmas.bend as L

def add_zero_twice(n: Nat) -> {Nat.add(Nat.add(n, 0n), 0n) == n : Nat}:
  ?TODO
