# Assumptions the way bend2 can state them: W has no value, and a def that
# recurses on a W never unfolds. `w` is the token (trim.ts).
type W is Data:
  W.more{w: W}

type Rel<-A: Data, -r: A -> A -> Data, -a: A, -b: A> is Data:

def Rel_one(w: W, -A: Data, -r: A -> A -> Data, -a: A, -b: A, -h: r(a, b)) -> Rel<A, r, a, b>:
  match w:
    case W.more{v}:
      Rel_one(v, A, r, a, b, h)

def Rel_tail(w: W, -A: Data, -r: A -> A -> Data, -a: A, -b: A, -c: A, -hab: Rel<A, r, a, b>, -hbc: r(b, c)) -> Rel<A, r, a, c>:
  match w:
    case W.more{v}:
      Rel_tail(v, A, r, a, b, c, hab, hbc)

def Rel_rec(w: W, -A: Data, -r: A -> A -> Data, -a: A, -motive: @a1:A -> Rel<A, r, a, a1> -> Data, -one: @b:A -> @h:r(a, b) -> motive(b, Rel_one(w, A, r, a, b, h)), -tail: @b:A -> @c:A -> @hab:Rel<A, r, a, b> -> @hbc:r(b, c) -> motive(b, hab) -> motive(c, Rel_tail(w, A, r, a, b, c, hab, hbc)), -a2: A, -t: Rel<A, r, a, a2>) -> motive(a2, t):
  match w:
    case W.more{v}:
      Rel_rec(v, A, r, a, motive, one, tail, a2, t)

# the token is not searched for, and no equality is offered: a few thousand
# steps (two million with both)
def rel_trans(+w: W, -A: Data, -r: A -> A -> Data, +a: A, +b: A, +c: A, +hab: Rel<A, r, a, b>, +hbc: Rel<A, r, b, c>) -> Rel<A, r, a, c>:
  ?TODO

# a lambda's variable used twice is written +a
def twice(-A: Data, -B: Data, f: A -> A -> B, k: (A -> B) -> B) -> B:
  ?TODO

# two binders of one lambda renamed under an `x` (the engine once gave both
# the same name)
type T<-A: Data, -r: A -> A -> Data> is Data:

def mk(w: W, -A: Data, -r: A -> A -> Data) -> T<A, r>:
  match w:
    case W.more{v}:
      mk(v, A, r)

def named(+w: W, -A: Data, -r: A -> A -> Data, +x: A) -> T<A, r>:
  ?TODO
