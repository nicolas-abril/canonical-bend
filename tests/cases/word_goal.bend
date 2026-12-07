# A statement about machine words is a goal like any other (the literal 0 is a
# constant that unfolds to its bits), but this one needs an induction over 32
# bits that the search does not find.

def add_zero(a: U32) -> {(a + 0 : U32) == a : U32}:
  ?TODO
