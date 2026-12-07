# A template (List.map takes its function as a ~ argument) is a def like any
# other where it stands in a type.

import Base

def inc(x: Nat) -> Nat:
  1n+x

law map_length:
  for xs: List<Nat>
  {List.length(&1, Nat, List.map(~Nat, ~Nat, ~inc, xs)) == List.length(&1, Nat, xs) : Nat}

def map_length(xs):
  ?TODO

law map_one:
  for x: Nat
  {List.map(~Nat, ~Nat, ~inc, [x]) == [1n+x] : List<Nat>}

def map_one(x):
  ?TODO
