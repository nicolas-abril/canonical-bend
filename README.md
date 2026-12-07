# canonical-bend

`canonical-bend` fills the `?TODO` holes of a Bend 3
file with terms found by exhaustive type-inhabitation search, in the style of
Chase Norman's [Canonical](https://github.com/chasenorman/Canonical). It works
as a tactic: give it a file whose proofs or programs have holes (in the file
itself or in the files it imports), and it searches for each hole's term,
checks it with `bend3`, and splices it in, or says why it could not.

No language model is involved anywhere: the search is a port of
[Canonical-min](https://github.com/chasenorman/Canonical-min), and every term
it keeps is accepted by `bend3 --verdict`, so soundness lives in bend3.

## Credit

The search is a Rust port of **Canonical-min** by **Chase Norman** (MIT
license): its term representation (η-long terms as metavariables with explicit
substitutions, types as telescopes), its type checker, the continuation trick
that turns the checker into a constraint solver, and its iterative deepening
search with the entropy budget and the "rigid first, else rightmost" choice of
the next metavariable. `src/kernel.rs` and `src/search.rs` are the port; the
MIT notice is in `LICENSE`. Canonical-min is a simplified reference for
Canonical; see the Canonical repository for the real tactic in Lean.

## Build

    cargo build --release

This gives one binary, `target/release/canonical-bend`, with no dependencies.
It needs a stock `bend3` binary at run time, found through `$BEND3` (or
`--bend3 PATH`, or `bend3` on `PATH`); Base is the `base.bend` beside it, or
`$BEND_BASE`.

## Use

    BEND3=/path/to/bend3 canonical-bend FILE.bend [options]

    --hole NAME        only holes inside def NAME (or on line NAME); repeatable
    --timeout S        budget per hole, search and checks, in seconds (default 30)
    --depth N          iterative deepening rounds, 0 for no limit (default 0)
    --count N          candidates to check with bend3 per hole (default 100)
    --premise NAME     add a def to the premises; repeatable
    --only-premises    premises are only Equal.sym/trans/cong, the defs named in
                       the goal and context, and --premise ones
    --no-pairs         no simultaneous case splits on two variables
    --in-place         write the filled files over the originals
    --out PATH         write the filled main file to PATH
    --json             print the report as JSON
    --bend3 PATH       bend3 binary
    --bend3-timeout S  limit per bend3 call (default 60)
    --max-mem MB       memory bound of the search (default 2048)
    --verbose          progress and every candidate on stderr

Without `--in-place` or `--out` nothing is written: the report shows each
hole's term. The exit status is 0 iff every asked hole was filled.

Example (`tests/cases/nat_add_zero.bend`):

```python
import Base

def add_zero(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  ?TODO
```

```
$ canonical-bend tests/cases/nat_add_zero.bend
nat_add_zero.bend:5:3 in add_zero: FILLED (0.5s, 1 candidates, 59489 nodes)
    match n:
      case 0n:
        {==}
      case 1n+(+np):
        Equal.cong(Nat, Nat, x => 1n+x, Nat.add(np, 0n), np, add_zero(np))
```

Each hole gets one of these statuses:

- `filled`: a term was found and bend3 accepted the file with it;
- `refused`: the search produced candidates but bend3 refused all of them
  (the report shows bend3's last message);
- `not found`: no term within the budget (timeout, memory or depth);
- `unsupported`: the goal or context is outside the fragment below;
- `error`: bend3 could not show the hole's goal (for instance, the file
  fails before the hole).

## How it works

1. **Holes.** The file and its imports (relative paths; Base is built in) are
   copied to a scratch directory. Holes are filled file by file, dependencies
   first, top to bottom; later holes see the earlier ones' terms (a filled
   program unfolds for the proofs after it).
2. **Goal.** For each hole, the tool replaces that one `?TODO` with a named
   hole and runs `bend3 --verdict`, which stops there and prints the goal and
   the context in surface syntax; the other holes stay `?TODO`.
3. **Problem.** The goal and context are parsed and translated, with the
   globals in scope, into one Canonical-min problem: a telescope of constants
   followed by the goal. The constants are
   - Bend datatypes (a type former and its constructors, with the datatype
     parameters as explicit arguments, irrelevant to equality),
   - defs, each with its type and, when its body is a `match` tree, lets and
     expressions, a compiled case tree, so that the equality judgment unfolds
     `Nat.add(1n+p, b)` to `1n+Nat.add(p, b)`,
   - equality: `{a == b : T}`, reflexivity `{==}`, and Bend's rewrite
     `%e : P; body` as an eliminator `(e : a == b) (P : A -> Type) (P a) -> P b`,
   - the hole's local variables,
   - induction: for a hole that is a whole statement, a case split on a local
     variable of a datatype (or on two at once), whose cases bind the
     constructor's fields, re-bind the hypotheses that mention the variable,
     and get an induction hypothesis for each recursive field (a recursive
     call of the enclosing def; the parameters before the one that shrinks
     stay unchanged and the ones after it are generalized, as Bend's
     termination check requires); for a hole inside a `match` the enclosing
     def's parameters already matched give induction hypotheses the same way.
4. **Search.** Canonical-min's iterative deepening search over head
   assignments, with stuck judgments kept as constraints on the metavariable
   that blocks them. Premises (the heads the search may use) are, by default,
   the defs above the hole in its file, the defs of the files it imports, the
   defs named in the goal and context, and `Equal.sym`, `Equal.trans` and
   `Equal.cong`; plus the constructors and type formers of the datatypes in
   play. `--only-premises` and `--premise` narrow or extend this.
5. **Check.** Each solution is printed as Bend 3 syntax (`match` blocks,
   `%e : P` rewrites with `_` marking the motive, recursive calls, `1n+x`
   numerals, `x => e` lambdas), spliced in place of the hole, and checked
   with `bend3 --verdict` on the whole file. The first one bend3 accepts is
   kept; refused ones are skipped and the search goes on, up to `--count`
   candidates. This is also how a program hole meets its spec: defs below the
   hole that state facts about it (`{double(3n) == 6n : Nat}` by `{==}`) make
   bend3 refuse every candidate that violates them.

The tool calls bend3 a few times per hole (about 60 ms each for small files)
and enforces `--bend3-timeout` on each call; the search stops at `--timeout`
and at `--max-mem` (counted by its own allocator).

## The fragment

Supported:

- datatypes with parameters (`Nat`, `List<a, A>`, user types, types from
  imported modules), constructors, `Nat` literals and `1n+e`, list
  literals and `h <> t`;
- defs whose types are Π-types (`@x:A -> B`, `A -> B`, erased and
  duplicable parameters), with bodies made of `match` (several scrutinees,
  nested and literal patterns, wildcards), lets and expressions, used both
  as premises and for definitional unfolding;
- equality types, `{==}`, rewriting, `{a != b : T}` as a function to
  `Empty`, a `match` with no cases on a variable of type `Empty`;
- quantities and kinds as far as they appear in types (`&0`, `&1`, `&2`,
  `Kind(q)`, `Type`, `Data`; kinds are all identified with one universe);
- holes as a whole def body, as a statement in a `match` case, or as an
  expression (an argument of a call, for instance).

Out of scope (such holes are reported `unsupported`, or the defs involved
are used without unfolding):

- U32/F32/String/Char literals and operator expressions (`(a + b : T)`);
- pairs, sums and dependent pairs (`A & B`, `A | B`, `&x:A -> B`),
  tuples, arrays, `do` blocks, effects, templates as anything but plain
  parameters, laws (`law`) and `exs` witnesses;
- destructuring lets, named rewrites (`%e@E`), `@unsafe` defs;
- universe levels and quantity checks: the search treats kinds loosely and
  ignores linearity; bend3 refuses what violates them, and the search moves
  on to the next candidate;
- case splits on a hole that is not a whole statement, induction
  hypotheses from nested case splits (only the first variable of a
  split gets them), and generating helper defs.

The search is exhaustive and complete for its term language only within the
budget; terms are found in order of size, so big proofs (several rewrites in
a row) may need long timeouts.

## Tests

    cargo build --release
    BEND3=/path/to/bend3 tests/run.sh

`tests/cases/` has induction on `Nat` and `List` (`add_zero`, `add_succ`,
`append_nil`, `length_append`), holes inside a body (a `match` case and a
call argument), a program hole with a spec (`double`), a hole in an imported
file used by the importing file's hole, a false goal (not found) and a goal
outside the fragment (unsupported). On a shared machine, run the script under
your own time and memory limits; each case also has `--timeout 30 --max-mem
1024`.

## License

MIT, see `LICENSE`. The search is a port of Canonical-min, MIT, by Chase
Norman.
