# Literals: a U32, a String, an F32 and a Nat too large to write as successors
# are constants that unfold one layer, as bend2 unfolds them. A closed
# computation is {==}, which is offered before any search.

import Base

def twice(+x: U32) -> U32:
  U32.add(x, x)

law twice_three:
  {twice(3) == 6 : U32}

def twice_three():
  ?TODO

law keeps_u32:
  for x: U32
  for e: {x == 7 : U32}
  {7 == x : U32}

def keeps_u32(x, e):
  ?TODO

def greet(name: String) -> String:
  String.append("hello ", name)

law greet_bob:
  {greet("bob") == "hello bob" : String}

def greet_bob():
  ?TODO

law str_sym:
  for s: String
  for e: {s == "abc" : String}
  {"abc" == s : String}

def str_sym(s, e):
  ?TODO

law big_nat:
  for n: Nat
  for e: {n == 1000n : Nat}
  {1000n == n : Nat}

def big_nat(n, e):
  ?TODO

law float_sym:
  for x: F32
  for e: {x == 1.5 : F32}
  {1.5 == x : F32}

def float_sym(x, e):
  ?TODO
