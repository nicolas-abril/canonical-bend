# Side goals, and the cases of a recursive call.
#
# cancel_left needs cancel_right at an equation that is not among the
# hypotheses: the search proposes cancel_right(a, b, n, ?), and the equation
# is a hole of its own, filled from h and add_comm. parity needs the two
# cases of its own result at the predecessor: a recursive call cannot be the
# subject of a match, so it goes to a lambda-match with a hole in each arm.
# either is closed before any search: a constructor whose field is an
# equation that holds by evaluation.

def add(a: Nat, b: Nat) -> Nat:
  match b:
    case 0n:
      a
    case 1n+p:
      1n+add(a, p)

def flip(b: Bool) -> Bool:
  match b:
    case True{}:
      False{}
    case False{}:
      True{}

def even(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      flip(even(p))

def add_comm(+a: Nat, +b: Nat) -> {add(a, b) == add(b, a) : Nat}:
  ?TODO

def cancel_right(+a: Nat, +b: Nat, +n: Nat, +h: {add(a, n) == add(b, n) : Nat}) -> {a == b : Nat}:
  ?TODO

def cancel_left(+a: Nat, +b: Nat, +n: Nat, +h: {add(n, a) == add(n, b) : Nat}) -> {a == b : Nat}:
  ?TODO

def parity(+n: Nat) -> Either<&1, &1, {even(n) == True{} : Bool}, {even(n) == False{} : Bool}>:
  ?TODO

def either(+y: Nat) -> Either<&1, &1, {y == 42n : Nat}, {add(30n, 7n) == 37n : Nat}>:
  ?TODO
