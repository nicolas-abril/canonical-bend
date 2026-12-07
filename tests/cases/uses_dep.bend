# A hole whose proof needs a lemma of an imported file, which has a hole of
# its own: the import is filled first.

import ./dep/lemmas.bend as L

def add_zero_twice(n: Nat) -> {Nat.add(Nat.add(n, 0n), 0n) == n : Nat}:
  ?TODO
