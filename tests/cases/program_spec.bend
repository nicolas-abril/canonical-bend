# A program hole; the defs below it are its spec, which bend3 checks for
# every candidate.
import Base

def double(n: Nat) -> Nat:
  ?TODO

def double_0() -> {double(0n) == 0n : Nat}:
  {==}

def double_3() -> {double(3n) == 6n : Nat}:
  {==}
