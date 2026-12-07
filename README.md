# canonical-bend

`canonical-bend` fills the `?TODO` holes of a [Bend 2](https://github.com/bendlang/bend)
file with terms found by Chase Norman's [Canonical](https://github.com/chasenorman/Canonical),
a solver for type inhabitation. It works as a tactic: give it a file whose
proofs or programs have holes (in the file itself or in the local files it
imports), and for each hole it asks bend2 for the goal, has Canonical search
for a term, checks the term with bend2, and splices it in, or says why it
could not.

No language model is involved: the search is Canonical's, and every term kept
was accepted by bend2's checker on the whole file, so soundness lives in
bend2.

```python
def add_zero(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  ?TODO
```

```
$ canonical-bend tests/cases/nat_add_zero.bend
tests/cases/nat_add_zero.bend:4:3 in add_zero: FILLED (0.31s, 3 searches, 2 candidates, 53177 steps)
  match n:
    case 0n:
      {==}
    case 1n+np:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(np, 0n), np, add_zero(np))
1 of 1 filled (10 bend2 checks)
```

## What it is made of

- **Bend 2 itself, as a library** (`src/`, TypeScript, run by Bun). bend2 is
  one TypeScript file, `bend2/bend.ts`; the tool imports it and works on its
  terms. Goals and contexts are the terms bend2's checker reports at a hole,
  definitions are read from bend2's book, types are normalized by bend2's
  evaluator, candidates are printed by bend2's printer and checked by bend2's
  checker, all in the same process (a check of a small file takes about 2 ms).
  Nothing of Bend is parsed or re-implemented here.
- **Canonical itself, as a command** (`engine/`, Rust). Canonical is a Rust
  workspace; `engine/` is a short `main` around its `canonical-core` and
  `canonical-compat` crates. It reads a problem in Canonical's own JSON format
  (the one its Lean tactic exports) and streams the terms it finds. The type
  theory, the constraint solving, the heuristics and the parallel iterative
  deepening are all upstream's.
- **One patch to Canonical: quantities.** Canonical was written for Lean,
  where a variable may be used any number of times; bend2 counts uses. The
  crates come from a [fork](https://github.com/nicolas-abril/Canonical) that
  is upstream at a pinned commit plus one change (about 150 lines, see below):
  a declaration may carry a quantity, and the search refuses an assignment
  that uses a variable more often than its quantity allows. A problem with no
  quantities searches exactly as upstream does.

Earlier versions of this tool targeted Bend 3 and carried a hand port to Rust
of [Canonical-min](https://github.com/chasenorman/Canonical-min), the
simplified reference implementation, extended with case trees. That is gone:
the real Canonical has reduction rules, a parallel search and better
heuristics, and a port only had to be kept in step with it. The Bend 3
version is kept, unmaintained, on the `bend3` branch.

## Setup

Needs [Bun](https://bun.sh) (tested with 1.3) and a recent stable Rust (1.84
is too old for Canonical's dependencies; tested with 1.99).

    scripts/fetch-bend.sh                                      # bend2, at the commit in vendor/bend2.rev
    cargo build --release --manifest-path engine/Cargo.toml    # Canonical; a few minutes the first time

`scripts/fetch-bend.sh REV` fetches another commit or branch of
`bendlang/bend`; `--bend2 DIR` or `$BEND2_DIR` points the tool at the `bend2/`
directory of a checkout instead (the directory with `bend.ts` and
`base.bend`). The tool follows bend2's internal API, which is not a stable
interface: after a bend2 change that touches it, `tests/run.ts` says so.

## Use

    canonical-bend FILE.bend [options]

    --hole NAME        only the holes of the def NAME, or the hole at line NAME
                       (or LINE:COL); may be repeated
    --timeout SECONDS  time for each hole (default 30)
    --count N          candidates checked by bend2 per search (default 16)
    --premise NAME     a def the search may also use; may be repeated
    --only-premises    use only the defs the goal names and the --premise ones
    --no-pairs         no case splits on two variables at once
    --split-depth N    nested case splits (default 2; 0 for none)
    --no-linear        do not have Canonical count uses: it then proposes terms
                       that use a variable more often than bend2 allows, and
                       bend2 refuses them one by one
    --in-place         write the filled holes back to the files
    --out PATH         write FILE.bend with its filled holes to PATH
    --json             the report as JSON
    --verbose          the searches and every candidate, on stderr
    --dump DIR         write every problem given to Canonical to DIR, as JSON
    --bend2 DIR        the bend2/ directory of a bendlang/bend checkout
    --engine PATH      the canonical-engine binary (default $CANONICAL_ENGINE,
                       then engine/target/release/canonical-engine)
    --threads N        Canonical's threads (default 4)
    --max-mem MB       Canonical's memory, per search (default 2048)
    --ai               Canonical's learned premise weighting (it comes in about
                       a second into a search; its effect was not measured here)

Without `--in-place` or `--out` nothing is written: the report shows each
hole's term. The exit status is 0 when every hole asked for was filled, 1
when one was not, 2 on misuse.

Each hole gets one of these statuses:

- `filled`: a term was found and bend2 accepted the file with it;
- `refused`: Canonical found terms but bend2 refused them all (the report
  shows bend2's last message);
- `not found`: no term within the time (if bend2 refused some of the terms
  found along the way, the report says how many and shows the last message);
- `unsupported`: the goal is outside the fragment below, or the hole sits
  where bend2 infers a type and so has no goal;
- `error`: bend2 does not reach the hole (the file fails before it).

## How it works

1. **Holes.** The file and the local files it imports are copied to a scratch
   directory and filled there, dependencies first, top to bottom. A later hole
   sees the earlier ones filled (a filled program unfolds for the proofs after
   it); a def with a hole still in it is used by its type.
2. **Goal.** The hole is renamed to a named hole, which bend2's checker
   refuses with the type it expected and the context it had, as terms. The
   def's left-hand side at the hole and the variables a `match` may still
   scrutinize there are rebuilt by walking the def's body as the checker does.
3. **Problem.** Goal, context and the definitions they reach become one
   Canonical problem (`src/translate.ts`, `src/problem.ts`):
   - a datatype is a type former and its constructors (with the datatype's
     parameters as arguments again: bend2 leaves them out of constructor
     terms);
   - a def is a symbol with reduction rules, one per leaf of the tree of
     lambda-matches bend2 flattens its body to, so that `Nat.add(1n+p, b)`
     computes to `1n+Nat.add(p, b)` inside Canonical's unifier;
   - equality is `{a == b : T}` with `{==}` and bend2's rewrite `%e : P; body`
     as an eliminator; Base's `Equal.sym`, `Equal.trans` and `Equal.cong` come
     with rules saying they compute on `{==}`, which keeps the search from
     building detours through them;
   - the search may apply the local variables, the defs named in the goal and
     the context, the three equality lemmas, `Empty.absurd` when an `Empty` is
     around, the constructors of the datatypes in play, the defs above the
     hole in the file and its imports (`--only-premises` leaves those out),
     and the `--premise` ones (the way to offer a Base function the goal does
     not name);
   - recursion: for each variable that is a strict part of a pattern of the
     def's left-hand side, a hypothesis whose type is the def's own type at
     that variable, with the parameters before it as they are and the ones
     after it free. That is the recursive call bend2's termination check
     accepts, and it prints as one.
4. **Quantities.** Every binder of the problem carries bend2's quantity: `-`
   (erased), linear, or `+` (any number of uses). The engine counts as bend2's
   checker does: an argument for a `-` parameter is dead and nothing in it is
   a use (types, the endpoints of an equality, a rewrite's motive, a
   constructor's datatype parameters); every other position counts once; an
   erased variable admits no use that counts, a linear one at most one. A
   recursive call also consumes the variables it is passed. Refining a term
   only adds uses, so the engine drops a partial term as soon as it breaks a
   quantity, with everything that could have been built from it. A hole that
   sits in an erased position itself is searched without counting (the tool
   asks bend2: only where uses count does bend2 refuse the def's bare name
   for not being a smaller call).
5. **Search.** Canonical runs on the hole as it stands. A hole that is a whole
   statement can also be split: on each variable a `match` may scrutinize
   there, and on each pair of them, the tool writes the `match` with a hole
   per case and fills the cases in order as holes of their own, bend2 saying
   what each case's goal and context are; cases may be split again
   (`--split-depth`). The strategies share the hole's time by rounds of
   growing slices (0.25 s, 1 s, 4 s, ...), so a quick proof by induction is
   not starved by a direct search that never ends.
6. **Check.** Each term is printed as Bend 2 source and spliced in, and bend2
   checks the whole file. A term is kept when the file checks, or when bend2
   only stops at a comparison that a hole still open blocks. That is also how
   a program meets its examples: defs below the hole that compute with it
   (`{double(3n) == 6n : Nat}` by `{==}`) refuse every candidate that gets
   them wrong.

```python
def double(n: Nat) -> Nat:
  ?TODO

def double_0() -> {double(0n) == 0n : Nat}:
  {==}

def double_3() -> {double(3n) == 6n : Nat}:
  {==}
```

```
$ canonical-bend tests/cases/program_spec.bend
tests/cases/program_spec.bend:5:3 in double: FILLED (0.05s, 3 searches, 22 candidates, 807 steps)
  match n:
    case 0n:
      0n
    case 1n+np:
      2n+double(np)
```

## What to know

- **bend2 counts uses.** A parameter is consumed at most once unless it is
  declared `+` (and an erased one, `-`, cannot be matched). The search knows:
  it only builds terms that respect that, so a proof that needs a variable
  twice is not found while the variable is linear. Declare it `+n: Nat` (see
  `tests/cases/many_uses.bend`). Arguments in erased positions, like the
  endpoints passed to `Equal.cong`, do not count. What the search does not
  know is what the rest of the def already consumed around a hole that is
  one argument of a call: a term that reuses such a variable is still
  refused by bend2.
- **Examples underdetermine programs.** The search returns the first term the
  examples accept, which may be a constant.
- **One universe.** Every `Kind(q)` is one type of types for Canonical; bend2
  checks kinds on the way back.
- **bend2 runs in-process.** If bend2 does not terminate on a file, neither
  does the tool; bound it from outside when in doubt. Canonical runs as a
  child process under `--timeout` and `--max-mem`.

## The fragment

Canonical sees: datatypes with parameters and their constructors (`Nat`,
`Bool`, `List`, `Sigma` and tuples, user types), `Nat` literals up to 64,
function types and lambdas, defs whose bodies are matches, lets and
applications, equality with `{==}` and rewriting, `Empty`, quantities and
kinds where they appear in types.

Outside it, and so `unsupported` when the goal needs them, or left opaque
(used by type, without unfolding) when a def does: `U32`, `F32`, `Char` and
`String` literals and operators (the types themselves are fine as opaque
types), templates, `@unsafe` and foreign defs, rewrites inside a def's body
other than Base's equality lemmas, equalities between functions, datatype
families used as values. A hole where bend2 infers rather than checks has no
goal. Case splits happen only at holes that are whole statements, on
variables bend2 still lets a `match` scrutinize there.

## Tests

    bun tests/run.ts

fills a copy of every file of `tests/cases/` in place, compares each hole's
status with the expected one, and has bend2 check each filled file once more:
induction on `Nat` and `List`, holes inside a body, a `law`, programs from
examples, a user datatype, a hole in an imported file, a variable used twice,
a split on two variables, an absurd hypothesis, a false goal (not found) and
a goal outside the fragment. `bun run typecheck` (after `bun install`) type
checks `src/` against bend2's own types.

    bun tests/linear.ts

checks the engine's counting of uses against bend2's, on the holes of
`tests/linear/` (linear, erased and `+` variables, a lambda's binder, an
erased constructor field, a rewrite, recursive calls). Each hole has an
example no term satisfies, so bend2 judges every term found. Searched without
counting, about a third of the terms are refused by bend2 for their uses;
with counting none must be, and every term bend2 judged on other grounds
without counting must be found again.

## Credit and license

The search engine is **Canonical** by **Chase Norman** (MIT):
[chasenorman/Canonical](https://github.com/chasenorman/Canonical), built from
the fork [nicolas-abril/Canonical](https://github.com/nicolas-abril/Canonical)
(branch `linearity`: upstream plus the quantities patch) at the commit pinned
in `engine/Cargo.toml`. **Bend 2** is
[bendlang/bend](https://github.com/bendlang/bend) (Apache-2.0), fetched at the
commit in `vendor/bend2.rev` and not redistributed here. This repository is
MIT, see `LICENSE`.
