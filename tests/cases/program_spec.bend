# A program found from its specification: the hole is a function, and the
# defs below it are what bend2 checks it against.

def double(n: Nat) -> Nat:
  ?TODO

def double_0() -> {double(0n) == 0n : Nat}:
  {==}

def double_3() -> {double(3n) == 6n : Nat}:
  {==}
