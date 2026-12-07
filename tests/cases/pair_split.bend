# A proof by cases on two variables at once.

def and(a: Bool, b: Bool) -> Bool:
  match a:
    case True{}:
      b
    case False{}:
      False{}

def and_comm(a: Bool, b: Bool) -> {and(a, b) == and(b, a) : Bool}:
  ?TODO
