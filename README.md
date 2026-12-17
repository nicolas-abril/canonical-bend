# canonical-bend

`canonical-bend` fills the `?TODO` holes of a [Bend 2](https://github.com/bendlang/bend)
file with terms found by Chase Norman's [Canonical](https://github.com/chasenorman/Canonical),
a solver for type inhabitation. It works as a tactic: give it a file whose
proofs or programs have holes (in the file itself or in the local files it
imports), and for each hole it asks bend2 for the goal, has Canonical search
for a term, checks the term with bend2, and splices it in, or says why it
could not.

No language model is involved unless one is asked for: the search is
Canonical's, and every term kept was accepted by bend2's checker on the whole
file, so soundness lives in bend2. With `--refine`, a hole the search leaves
open is given to a language model, which writes the outline of the proof and
leaves its steps as holes for the search ([below](#partial-proofs-from-a-language-model));
its terms go through the same check. On a sample of the laws published on
BendHub, the search alone fills 58%, and 91% with a small model's part
([the numbers](#on-bendhub)).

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
  theory, the constraint solving, the heuristics and the parallel search (in
  rounds of growing fuel, the independent parts of a term searched apart) are
  all upstream's.
- **Two patches to Canonical.** The crates come from a
  [fork](https://github.com/nicolas-abril/Canonical) that is upstream at a
  pinned commit plus two changes:
  - *Quantities* (about 200 lines, see below). Canonical was written for
    Lean, where a variable may be used any number of times; bend2 counts
    uses. A declaration may carry a quantity, and the search refuses an
    assignment that uses a variable more often than its quantity allows; the
    parts of a term that could use the same linear variable are searched
    together. A problem with no quantities searches exactly as upstream does.
  - *Terms as they come, cheapest first* (`Prover::prove_each`). Upstream's
    prover returns its terms once it has the count asked for; this tool
    checks each term with bend2 as it comes and does not know how many it
    will need. Each term the search completes is given at once, and at the
    end of each round the round's terms that fit its fuel as a whole,
    cheapest first: parts searched apart each fit the fuel alone, and their
    combinations would otherwise be given in any order (nearly all of them
    one part's cheap alternatives, such as an erased argument's).

- **A language model, only when asked** (`--refine`). `src/refine.ts` has
  what the model is told and how its answer is read, `src/primer.md` what it
  is told of Bend 2, `src/model.ts` the two ways to reach it. The rest of the
  tool does not depend on it, and the Anthropic SDK is loaded only when the
  API is called.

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

fills the `?TODO`s of `FILE.bend` and of the local files it imports, writes
the files back with their holes filled, and says how each hole was filled or
why it was not. `canonical-bend` is the launcher at the root of the checkout;
link it from a directory of your `PATH` to call it from anywhere.

    --dry-run, -n      write nothing: show what would change, as a diff
    --no-deps          only the holes of FILE.bend, not of the files it imports
    --out PATH         write the filled FILE.bend to PATH and leave FILE.bend as
                       it is (the files it imports are then not filled either)
    --hole NAME        only the holes of the def NAME, or the hole at line NAME
                       (or LINE:COL); may be repeated
    --timeout SECONDS  time for each hole (default 30)
    --count N          candidates checked by bend2 per search (default 16)
    --premise NAME     a def the search may also use; may be repeated
    --only-premises    use only the defs the goal names and the --premise ones
    --no-pairs         no case splits on two variables at once
    --no-narrow        no search with only the defs the goal names (and the
                       --premise ones) before the one with every def above
                       the hole
    --split-depth N    nested case splits (default 2; 0 for none)
    --no-linear        do not have Canonical count uses: it then proposes terms
                       that use a variable more often than bend2 allows, and
                       bend2 refuses them one by one
    --no-simp          no rewriting of an equation's sides with the equations
                       at hand (premises, hypotheses, induction hypotheses)
    --no-forward       no steps on the hypotheses before the search: opening
                       the ones with one constructor, the consequences of an
                       equation between constructors, substitution
    --no-side-goals    a lemma's equation hypotheses are not left as holes of
                       their own: the search writes their proofs out itself
    --refine           for a hole the search leaves open, ask a language model
                       (Claude) for a partial proof: a term for the hole with
                       ?TODOs of its own, which bend2 checks and the search
                       fills. This sends the file, the files it imports and
                       the goals to Anthropic
    --refine-rounds N  answers asked of the model per hole (default 3)
    --refine-model ID  the model (default claude-opus-5-5)
    --refine-via HOW   api: the Anthropic API; claude: the claude command of
                       Claude Code (default: api if a key is set, else claude)
    --refine-alone     --refine with no search at all: the hole goes to the
                       model as it is, and its term has to be whole (for
                       measuring what the search adds)
    --partial          with --refine: a hole still not filled is replaced by
                       the best partial proof bend2 accepts, its open steps
                       left as ?TODO
    --json             the report as JSON
    --verbose          the searches and every candidate, on stderr
    --dump DIR         write every problem given to Canonical to DIR, as JSON
                       (and with --refine what the model was asked and said)
    --bend2 DIR        the bend2/ directory of a bendlang/bend checkout
    --engine PATH      the canonical-engine binary (default $CANONICAL_ENGINE,
                       then engine/target/release/canonical-engine)
    --threads N        Canonical's threads, per search (default 4)
    --max-mem MB       Canonical's memory, per search (default 2048)
    --no-ai            without Canonical's learned premise weighting (on by
                       default, as in the Lean tactic; it comes in about a
                       second into a search)

A file is written after each of its holes is filled, so a run that is stopped
keeps what it had found; a file that someone else changed in the meantime is
left as it is. The exit status is 0 when every hole asked for was filled, 1
when one was not, 2 on misuse.

For each hole the report gives its place, the term, and how it was found:

- by **evaluation**: `{==}`, both sides compute to the same value;
- by **matches and rewriting**, with no search;
- by **search**;
- by **a model's partial proof and search** (`--refine` only).

A hole that was not filled comes with its goal and the reason:

- **the statement is false**: the def's statement, evaluated at small values
  of its parameters, has an instance whose two sides are different values
  (the report shows it: `add_one(0n) would prove {1n == 0n : Nat}`). This is
  checked before any search, and a def found false is not used to fill the
  holes after it. It only speaks for parameters of datatypes and equations
  between values; a false statement about functions or machine words still
  ends as *time ran out*;
- **time ran out**: the search was still going at `--timeout`. A true
  statement the search does not reach and a false one the check above cannot
  refute both end here;
- **nothing in the search space**: every term that can be built from the defs
  in reach was tried;
- **bend2 refused every term found** (with bend2's last message);
- **no goal**: the hole sits where bend2 infers a type;
- **goal not translated**: bend2 itself cannot evaluate the goal;
- **bend2 stops before the hole**: the file fails before it (the error is
  shown once).

The run ends with a summary: how many holes were filled and how, the ones
that were not, by reason, and the fills that call a def that still has a
hole (such a def is used by its type, so the fill holds only once that def
is filled too). `--json` gives the same per hole (`status`, `how`, `reason`,
`goal`, `term`, `message`, `rests`, the counts), the files `written`, and with
`--dry-run` the `diff`. `status` is one of `filled`, `refused`, `not found`,
`unsupported`, `error`. With `--refine` a hole also has `asks` (the model's
answers), `refine` (what came of them, for a hole not filled) and `partial`
(the best partial proof bend2 accepts, or null).

## How it works

1. **Holes.** The file and the local files it imports are copied to a scratch
   directory and filled there, dependencies first, top to bottom. A later hole
   sees the earlier ones filled (a filled program unfolds for the proofs after
   it); a def with a hole still in it is used by its type.
2. **Goal.** The hole is renamed to a named hole, which bend2's checker
   refuses with the type it expected and the context it had, as terms. The
   def's left-hand side at the hole and the variables a `match` may still
   scrutinize there are rebuilt by walking the def's body as the checker does.
3. **`{==}` first.** A goal that is an equation is offered `{==}` before
   any search: bend2 computes both sides itself, with its literals and its
   native arithmetic, which the search's own evaluator only approximates.
   So is a constructor of the goal whose fields are all equations that hold
   by evaluation (`Inr{{==}}` for `Or(.., {37n == 37n : Nat})`).
4. **Rewriting.** What `simp` is to Lean's Canonical, with the proof written
   out, since bend2 has no tactic to replay one (`src/simp.ts`). Both sides
   of an equation are put in bend2's normal form and rewritten, left to
   right, with the equations at hand: the premises whose type ends in an
   equation (their parameters are pattern variables), the induction
   hypotheses, and the hypotheses that are equations (a variable on one side
   is replaced by the other side). Each step is `Equal.cong` of the
   equation's instance under the context it was applied in, the steps are
   chained by `Equal.trans`, and bend2 computes between them. If the sides
   meet, that is the proof. If they do not, the proof is written around one
   hole, the equation between the two normal forms, and that hole is searched
   like any other (but not rewritten again). An equation that only permutes
   its variables, like commutativity, is applied last and only when it brings
   the smaller term forward, which sorts a sum instead of looping; a step
   that would use a linear variable once too often is not taken.
5. **Steps on the hypotheses.** What Lean's front end does to a goal before
   Canonical sees it, as Bend statements in front of the hole
   (`src/forward.ts`). bend2 has no tactic for any of it, but its rewrite
   `%e : P; body`, a pattern on the left of `=` and a lambda-match in a
   motive are enough:
   - an equation between two different constructors closes the goal
     (`e : {1n+a == 0n : Nat}`: the motive is `Unit` at one constructor and
     `Empty` at the other, so `%e : motive; Unit{}` is a value of `Empty`);
   - an equation between two uses of one constructor gives the equations of
     its fields, by a rewrite whose motive projects the field;
   - a hypothesis of a datatype with one constructor is opened into its
     fields (`(c, p) = h`), and so is a recursive call whose result is one
     (through a lambda-match: a call cannot stand on the right of a pattern);
   - a hypothesis `x == t` or `t == x` on a variable rewrites a goal that is
     not an equation (the ones that are go through rewriting, above).

   A step that closes the goal is taken at once. One that leaves a hole
   comes after the hole's own search (8); the hole it leaves is filled like
   any other, more steps included. A linear hypothesis a step consumed is
   gone for what follows.
6. **Problem.** Goal, context and the definitions they reach become one
   Canonical problem (`src/translate.ts`, `src/problem.ts`):
   - a datatype is a type former and its constructors (with the datatype's
     parameters as arguments again: bend2 leaves them out of constructor
     terms);
   - a def is a symbol with reduction rules, one per leaf of the tree of
     lambda-matches bend2 flattens its body to, so that `Nat.add(1n+p, b)`
     computes to `1n+Nat.add(p, b)` inside Canonical's unifier;
   - a literal is a constant of its Base type: a `String` and a large `Nat`
     unfold one layer at a time, as bend2's own literals do (`"abc"` is
     `'a'` before `"bc"`), a `U32` or an `F32` stays closed (its 32
     constructors are more than the unifier can hold);
   - a template is a def like any other where it stands in a type, and the
     search may use the ones the goal or the context names;
   - a term with no form in Canonical's language (an equation between
     functions, a rewrite or a match inside a term) is kept whole, as a
     constant with the type of its position: the same term is the same
     constant, so a hypothesis still matches the goal and a lemma still
     takes it. Nothing of a goal is refused;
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
     accepts, and it prints as one;
   - the goal's own constructors, with the datatype's parameters filled in
     from the goal: the type of a field that speaks of the fields before it
     (the equation about a witness, in `Sigma<.., Nat, c => {b == add(a, c)}>`)
     is then part of the problem's statement, and the search computes with
     it while it looks for the witness;
   - side goals: a lemma, a hypothesis, an induction hypothesis or one of
     those constructors with an equation among its arguments is also given
     with that argument left open. The search goes by size, and the proof of
     such an equation written out (`Equal.trans` with all its sides) is
     larger than the use of the lemma it is an argument of; so the candidate
     comes back as `cancel_right(a, b, n, ?TODO)`, and the hole is filled
     after it, as any hole is: `{==}`, rewriting, a search of its own. Each
     such lemma is in the problem twice, and the engine makes about half the
     steps a second on it; so the problem without side goals is searched
     beside it, by a second engine, the threads and the memory shared
     between the two. (A problem of megabytes, which takes the engine all
     its memory to hold once, is searched without side goals only.)
7. **Quantities.** Every binder of the problem carries bend2's quantity: `-`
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
8. **Search.** Canonical runs on the hole as it stands. A hole that is a whole
   statement can also be split: on each variable a `match` may scrutinize
   there, and on each pair of them, the tool writes the `match` with a hole
   per case and fills the cases in order as holes of their own, bend2 saying
   what each case's goal and context are; cases may be split again
   (`--split-depth`). A recursive call whose result is a sum that states
   something (`Or` of two equations) is split the same way, by a
   lambda-match applied to the call, with a hole in each arm. A goal inside
   a def is first evaluated at small values of the variables in scope, as
   the def's statement is before anything: false at an instance its
   hypotheses admit, it has no proof, and neither the case nor the candidate
   that led to it is searched. A first round runs no search at all: `{==}` and
   rewriting, at the hole and under each match, for at most a second, which
   is where most proofs by induction end; then the same with the steps on
   the hypotheses. Then the strategies share the hole's time by rounds of
   growing slices (0.25 s, 1 s, 4 s, ...), so a quick proof by induction is
   not starved by a direct search that never ends. Every hole visited costs
   checks and a search, so what was there to try before a step comes
   first: a hole's own search before its steps, and its own matches before
   the matches under a step (but for a match on a field the step opened,
   which is often what the step was for). Where bend2 takes 20 ms or more
   over the file, the steps that leave a hole also wait for the second
   round.
9. **Check.** Each term is printed as Bend 2 source and spliced in, and bend2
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

## Partial proofs from a language model

Canonical finds a term when the goal is a few steps away, and has no plan
when it is not: which variable the induction is on, which lemma to rewrite
with, which fact to state on the way. Lean's tactic has `refine` for that:
the user writes the next step of the proof in a view, and the search goes on
from there. `--refine` gives that seat to a language model.

    canonical-bend FILE.bend --refine

Nothing is asked while the search fills a hole. For a hole it leaves open:

1. The model is given the file with the hole marked, the local files it
   imports, the declarations of Base named around the hole, the goal and the
   variables in scope as bend2 states them, the variables a `match` may take
   there, and a primer on proofs in Bend 2 (`src/primer.md`).
2. It answers with a term for the hole, which may have `?TODO`s of its own:
   the outline of the proof, with its steps left open.
3. bend2 checks the term as it is. Each of its holes is then filled as a hole
   in its own right, by everything above (evaluation, rewriting, the steps on
   the hypotheses, matches, search), all of them within the hole's
   `--timeout` once more.
4. A term bend2 refuses goes back to the model with bend2's message. If holes
   stay open, the model gets the proof as it stands, with what the search
   found written in, and the goal and scope of each open hole; a goal that is
   false at an instance is said to be. It answers again, up to
   `--refine-rounds` times (3 by default).

The hole is filled when a term with no hole left checks with bend2 on the
whole file, which is the test every term of the search passes: the model can
be wrong, and then nothing of its answer is kept. Its term stands where the
hole was and nowhere else: an answer that declares something, or has a hole
that is not `?TODO`, is sent back unread by bend2.

A hole that is still open after the last answer is reported as not filled,
with the best partial proof bend2 accepted (the one with the fewest holes
left, none of them known to be false) and, when the model named one, the
lemma it found missing. `--partial` writes that partial proof in the hole's
place, its open steps as `?TODO`, for a person or a later run to go on from.

```
$ canonical-bend suites/nng/nng.bend --hole le_total --timeout 5 --refine -n
suites/nng/nng.bend:416:3 in le_total: filled by a model's partial proof and search (23.03s, 25 searches, 10 candidates, 49207 steps, 1 answer of the model)
```

**What is sent.** With `--refine`, the text of the file and of the local
files it imports, and the goals of the holes, go to Anthropic. Without it
nothing leaves the machine. A file of more than 200 kB is given in part: its
head, the declarations next to the hole (what stands next to a lemma is most
often proved the way it is) and the ones named around it, with a line where
some are left out.

**Credentials.** `--refine-via api` calls the Anthropic API through its SDK
(`bun install` fetches it), with the credentials the SDK finds: a profile of
`ant auth login`, or `ANTHROPIC_API_KEY`. `--refine-via claude` runs the
`claude` command of Claude Code in print mode, with no tools, under the login
it has. The default is `api` when a key is in the environment, and `claude`
otherwise if the command is installed. The model is `claude-opus-5-5` unless
`--refine-model` names another.

### What it does on Canonical's suite

The six problems of the Natural Number Game that the search leaves open
([below](#on-canonicals-own-suite)) were run with `--refine` on 2026-12-08,
as the suite runs them (each alone, the search held to Lean's premise list,
5 s), with `claude-opus-5-5` through the `claude` command, once:

| problem | | answers | seconds, the 5 s of search included |
|---|---|---|---|
| `add_sq` | filled | 1 | 49 |
| `le_antisymm` | filled | 1 | 28 |
| `le_total` | filled | 1 | 25 |
| `le_two` | filled | 1 | 13 |
| `le_mul_right` | filled | 1 | 16 |
| `mul_left_cancel` | filled | 1 | 24 |

    bun suites/run.ts suites/nng/nng.bend --timeout 5 --only le_total -- --refine

That makes 74 of 74 with the model's part, against 68 without it; the Lean
file leaves all six as `sorry`. Read it for what it is: one run, on textbook
lemmas a model has seen proved many times, and each answer was a whole
proof, checked by bend2, with no step left to the search. The model reads
the whole file, so its proof may call a def above the hole that is not on
the problem's premise list: three of the six proofs do (`le_antisymm` calls
`add_right_eq_self`, `le_mul_right` `add_comm`, `mul_left_cancel`
`add_right_cancel`), and three stay within Lean's list.
`claude-haiku-5-5` filled the three it was tried on (`add_sq` at its second
answer, after bend2 refused the first).

The loop earns its keep where the model does not see the whole proof.
`mul_comm` in `tests/cases/refine.bend` stands in a file with `add` and
`mul` and no lemma about them. Of three answers, the first was accepted
with two holes the search could not fill, the second was refused by bend2,
and the third was accepted with one hole left, the fact
`{add(q, add(p, mul(p, q))) == add(p, add(q, mul(p, q))) : Nat}`, with the
model's remark that it needs a lemma the file does not have (`add_swap`, by
an induction of its own). `--partial` wrote that proof: the statement is
reduced to the one fact. What the model cannot do here is add the lemma: its
term stands where the hole was.

On BendHub's laws, where the file around a hole is a finished package, the
model's part is larger: [below](#with---refine).

## What to know

- **With `--refine` a run is not reproducible.** The model's answers vary
  from run to run, and so does what is filled; the terms kept are checked
  all the same.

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
  does the tool; bound it from outside when in doubt. A hole's time is read
  between bend2's checks, so a file that takes seconds to check overruns
  `--timeout` by up to one check. Canonical runs as a child process under
  `--timeout` and `--max-mem`: the search is asked to stop at the bound, and
  a thread of the engine that does nothing else ends the process, whatever
  the search is doing, at one and a half times it, two seconds after a
  SIGTERM it did not answer, or as soon as the tool that started it is gone.

## On BendHub

Measured on 2026-12-08 with a random sample of 1,500 of the laws published
on BendHub, each with its author's proof replaced by `?TODO` and the rest of
its package as published, `--timeout 20`, bend2 at the released Base. 305 of
them sit in files the released `bend` no longer checks; of the other 1,195:

| | laws | filled |
|---|---|---|
| all | 1,195 | 696 (58.2%) |
| the author's proof is `{==}` | 275 | 267 |
| the author's proof is one line | 561 | 451 (80.4%) |
| two to eight lines | 468 | 185 (39.5%) |
| nine lines or more | 166 | 60 (36.1%) |

More than half of the fills take under a second (median 0.55 s, nine in ten
under 6.9 s). 477 holes were not filled within the time, 10 searches ended
with nothing left to try, and 12 are in files that take bend2 itself longer
than that to check. Of the fills, 274 are `{==}`, 249 need no search
(rewriting and steps on the hypotheses, at the hole or under a `match`), and
173 come from the search: an application of a lemma above the hole (often the
author's own proof, to the letter) or a `match` with its cases searched.

What each part adds was measured by running every law twice, one after the
other on the same machine. Rewriting (2026-12-07, at the code of that day):
564 filled without it (`--no-simp`), 660 with. The steps on the hypotheses,
side goals, the goal's constructors and the counterexample check (this run,
against the code before them): 657 filled before, 696 after; 40 laws
gained, 18 of them without search, and one lost, which the code before
filled in the last of its 20 seconds.

### The goal's own premises first

Canonical goes by size, and every def it is offered is one more choice at
every hole: a file's defs can put a short proof out of reach. On DTTBench
with every def of the file offered, 20 of the 31 are filled; with the
problem's own premises, 31. So a hole is now searched first with the defs
its goal and hypotheses name and the `--premise` ones, for a quarter of each
round, and then with every def above it (`--no-narrow`: only the latter).
DTTBench with every def offered: 30 of 31. NNG the same way: 68 of 74,
against 67.

On the 1,500 laws drawn from BendHub, both ways back to back on the same
machine (2026-12-09, 20 s a law; 1,186 laws whose file checks that day): 701
filled against 690, 59.1% against 58.2%. 16 laws are gained and 5 lost, the
5 being ones the search filled in the last three seconds of the 20: the
first search takes time from the second. Files that bend2 takes a second or
more to check are left out of it (that was added after this run, for one law
of such a file that ran over its time).

### Upstream's new search

Canonical's search was rewritten upstream on 2026-12-15 (commit 5a26204,
"Independence": the parts of a term that no longer depend on each other are
searched apart). This tool moved to it on 2026-12-17. On the same 1,500 laws,
the engine before and after back to back on the same machines (20 s a law):
710 filled against 702. 13 laws are gained and 5 lost, and the time on the
697 both fill is the same (median 0.59 s against 0.58 s). One of the five,
`C.Int.abs`, shows what moved: the new search comes to `0n` before `n` in a
case of a `match`, bend2 cannot refute `0n` from that case alone, and the
other case then has no answer.

### With `--refine`

Of the 499 laws not filled above, 435 have a goal to give a model: the
other 64 are holes bend2 does not get to in the 20 s, or runs that were
killed. Each of the 435 was run again on 2026-12-08 with `--refine`: the
search first, then `claude-haiku-5-5` through the `claude` command, three
answers at most, once.

| | laws | the search | with the model |
|---|---|---|---|
| all | 1,195 | 696 (58.2%) | 1,089 (91.1%) |
| the author's proof is `{==}` | 275 | 267 | 268 |
| the author's proof is one line | 561 | 451 (80.4%) | 520 (92.7%) |
| two to eight lines | 468 | 185 (39.5%) | 425 (90.8%) |
| nine lines or more | 166 | 60 (36.1%) | 144 (86.7%) |

    canonical-bend FILE.bend --refine --refine-model claude-haiku-5-5

393 of the 435 were filled (90.3%): 328 from the model's first answer, 57
from its second (after bend2 refused the first, or the search left a hole of
it open), 8 from its third. The 64 never given to it count as not filled.
Every proof counted was checked by bend2 on the whole file, like the
search's; a proof cannot lean on a lemma further down that leans on the law
itself, because bend2 takes a file's defs in order.

**What it cost.** $14.84 for the 435 laws, as the `claude` command reports
it: 3.4 cents a law (median 1.5), for 592 answers, 32 million tokens read
and 5 million written. A law took 39 s at the median, the search before
the model included, and nine in ten under 144 s.

**The larger model.** A random 30 of the 435 were also run with
`claude-opus-5-5`. On the 25 of them both models were given, it filled 22
for $14.36, and `claude-haiku-5-5` 21 for $0.62. For this work the small
model is the one to use; the default stays the large one, for the proofs
where a plan is harder to find.

**Whose work it is.** 379 of the 393 proofs are whole terms as the model
wrote them, with bend2's refusals sent back to it when there were any. In 14
it left steps as holes and the search filled them. Of the 42 not filled, 36
end with a partial proof bend2 accepts, its open steps left as `?TODO` (what
`--partial` writes).

**The model alone.** To see what the search adds, the 696 laws the search
fills were given to the same model with no search at all (2026-12-09,
`--refine-alone`: the hole goes to the model as it is, its term has to be
whole, three answers at most, once). It filled 684 of them (98.3%), 652 from
its first answer, for $7.51. With the 379 proofs it wrote whole on the other
435, that makes the model alone:

| | filled, of 1,195 | paid for the model |
|---|---|---|
| the search | 696 (58.2%) | nothing |
| `claude-haiku-5-5` alone | 1,063 (89.0%) | $22.35 |
| the search, then `claude-haiku-5-5` | 1,089 (91.1%) | $14.84 |

So the model alone does nearly all of it, and the search before it is worth
26 laws and a third of the bill: the 12 of its own 696 that the model misses
(9 it found by search, 3 by rewriting), the 14 where it closed the holes of
the model's term, and $7.51 not spent. For 58% of the holes nothing is sent
anywhere, and the answer comes in half a second at the median, against 7 s
for the model's. The 1,063 is a floor by a few: on the 435 the model was
told it could leave holes, and the 14 proofs where it did are not counted
for it, though it might have written some of them whole.

**Read it for what it is.**

- The setting is one hole in a finished package. The model reads the file
  with every other proof in place, and a law's neighbours are often proved
  the way it is: a one-line call of the lemma that does the work, or a
  family of lemmas of one shape. 214 of the 393 proofs are the author's to
  the letter (spacing aside), and for 16 of those the same text stands
  elsewhere in what the model is shown, as the proof of a twin lemma. This
  measures filling a hole in a package, and says nothing of writing a
  package's proofs from nothing.
- The packages are public: the model may have seen some of them.
- One run. Another would fill other laws at the margin.
- Three passes make the 435: 357 at `--timeout 10`; 63 in files of more
  than 200 kB, run after the tool learned to give such a file in part (57
  filled); 15 in files bend2 takes more than 10 s to check, at `--timeout
  20` (13 filled).
- The packages' text went to Anthropic for this run, and none of it is in
  this repository.

## On Canonical's own suite

Upstream Canonical publishes its results on the Natural Number Game
(`lean/Results/NNG-Canonical.lean`): 74 problems, 62 solved by the Lean tactic
with a premise list each, 12 left as `sorry`. `suites/nng/nng.bend` states the
same 74 in Bend 2, each a def whose body is a hole, with Lean's arithmetic
(recursion on the second argument) and Lean's premise lists; the file's
header says what had to change (`≤` is the game's own `∃ c, b = a + c`, the
axioms are functions, no classical axiom).

    bun suites/run.ts suites/nng/nng.bend --timeout 5

runs every problem by itself, the other holes left open, the search held to
the problem's premises as Lean's is. Measured on 2026-12-08, the two tools on
machines of the same kind, Lean's at its own timeouts (`suites/nng/RESULTS.md`
has every problem):

| | Lean Canonical | canonical-bend, 5 s | canonical-bend, 30 s |
|---|---|---|---|
| the 62 Lean's file solves | 59 | 62 | 62 |
| the 12 it leaves as `sorry` | | 6 | 6 |
| time on the 59 both solve in 5 s: median | 0.020 s | 0.052 s | |
| the same, mean | 0.18 s | 0.27 s | |

With upstream's new search (2026-12-17, 30 s): the same 68.

On what both solve, Lean's tactic is quicker on 42 problems and this tool on
17. 45 of this tool's 68 proofs need no step of the engine: `{==}`, rewriting
and the steps on the hypotheses, at the hole or under a `match`. Each part
taken away, at 5 s: 54 of the 74 without rewriting (`--no-simp`), 58 without
the steps on the hypotheses (`--no-forward`), 67 without side goals
(`--no-side-goals`). Three problems go the other way (`add_right_cancel`,
`one_le_of_ne_zero`, `le_zero`: no proof from Lean's tactic in its 5 s here),
and so do six that the Lean file leaves as `sorry` (`algorithm_2`, `one_pow`,
`mul_pow`, `le_one`, `mul_right_eq_one`, `mul_ne_zero`). The six not filled
(`add_sq`, `le_antisymm`, `le_total`, `le_two`, `le_mul_right`,
`mul_left_cancel`) are `sorry` in the Lean file too; with `--refine` a
language model wrote a proof of each that bend2 accepts
([above](#what-it-does-on-canonicals-suite)).

The two do not play the same game, though. Lean's tactic hands its search
`simp`, and the Lean file states the problems on Lean's own `Nat`, whose
library already holds many of them: 41 of its 59 proofs go through `simp`,
with lemmas such as `Nat.add_assoc`, `Nat.succ_mul` and `Nat.pow_add`, and its
proof of `mul_assoc` is `simp only [Nat.mul_assoc]`. Here `add`, `mul` and
`pow` are new defs and nothing is known about them but the premises (one
more than Lean's for `le_trans`: Lean's `Nat.le` proves it with no
arithmetic, here the two witnesses are added, so `add_assoc` is a premise).

### Beside Lean's front end

The engine is the same. What Lean's tactic does around it, and what stands
for it here:

| Lean's `canonical` | here |
|---|---|
| a constructor's type parameters are read off the goal | the goal's constructors are given to the search with their parameters filled from the goal; one whose fields are equations that hold by `{==}` is tried before any search |
| `destruct`: structures in the context are opened first | steps on the hypotheses (`src/forward.ts`): a hypothesis of a one-constructor type is opened, and so is the result of a recursive call |
| constructor lemmas in the simp set (`reduceCtorEq`, `injEq`) | an equation between different constructors closes the goal; one between the same constructor gives the equations of its fields; one with a variable alone on a side is substituted |
| `simp` inside the unifier, with the lemmas given | rewriting before the search, its proof written out (`src/simp.ts`), and side goals: an equation a lemma asks for is left as a hole and proved after the lemma is chosen (`{==}`, rewriting, steps, a search of its own). Not done: rewriting inside a type while two types are unified |
| recursors as premises | `match`, the induction hypothesis a guarded recursive call; a `match` on the result of a recursive call |
| `monomorphize`: instances of type classes | nothing to do: Bend has no type classes. Templates are used at the types the goal names |
| `refine`: the user writes the next step of the proof in a view, and the search goes on from there | `--refine`: a language model writes the next steps, as a term with `?TODO`s that bend2 checks and the search fills; `--partial` leaves what is not finished in the file, for a person or the next run |
| `count`: several proofs | not done: the first term bend2 accepts is written |
| `pi`, the `Canonical2` front end with a language model | not done |

One thing here has no counterpart there: a statement is first evaluated at
small values (`src/refute.ts`), the def's and each goal a step or a side goal
leaves, and one that is false there gets no search.

What Bend itself rules out: a proof cannot `match` after a statement (only a
field of what was just opened), so a pair inside an expression hole stays
closed (`le_total` needs that, and the proof a model wrote for it takes the
pair apart with a lambda-match, a form the search does not write there), and
a linear hypothesis opened by a step is
gone for the lemma that wanted it whole, which is why the hole's own search
runs before its steps.

The rest of upstream's results either needs Mathlib (sets, reals, groups,
topology) or resynthesizes Lean's own prelude (universes, instances,
`Decidable`); a few items of the latter have a Bend twin, the files as they
stand do not.

## On DTTBench

[DTTBench](https://github.com/chasenorman/DTTBench) is the benchmark of
Canonical's authors: 31 type inhabitation problems from Lean's standard
library and Mathlib (equality, order, logic, the closures of a relation,
Cantor's theorem), each one closed type whose answer is a term with a lambda
in it that no first-order prover writes, most often the motive of a
recursor. `suites/dttbench/dttbench.bend` states them in Bend 2.

    bun suites/run.ts suites/dttbench/dttbench.bend --timeout 10

Measured on 2026-12-09, one run, with the engine before upstream's new
search: all 31 are filled, median 0.05 s, slowest 1.08 s (`Eq_congr`). The
Lean tactic, run here on the same machine (CanonicalLean v4.34.0,
`canonical 10` in place of the Lean files' `canonical_min`, each term put
back in the file and checked by Lean), fills the same 31, its slowest also
`Eq_congr` at about 1.1 s of search.

With upstream's new search (2026-12-17): 30 of 31 on the same laptop, all 31
on the cluster's machines. `EqvGen_mono` takes the new search 3.3 million
steps where the one before took 274 thousand: 6.6 s on the cluster, over the
10 s on the laptop. Lean's own export of the problem behaves the same in the
engine (10 s on one thread against 0.9 s before), so the cause is upstream's
search, not this port. The other 30 are filled within 1.2 s (`Eq_congr`),
median 0.04 s.
`suites/dttbench/RESULTS.md` has every problem.

The port is not a transcription, and the file's header says why. In Lean a
problem takes its inductive type, constructors and recursor as hypotheses.
A Bend 2 def uses a parameter that is a function once, so here they are
declarations of the file: a type former is a datatype with no constructor,
and a constructor or a recursor is a def with the hypothesis's type and no
content. bend2 has no axioms, so such a def takes an argument `w` of a type
that has no value (the token) and recurses on it: bend2 takes it as total,
never unfolds it, and lets it be called any number of times. A problem
takes `w` too. The search is run with no match (a match on `w` would prove
anything), which is the benchmark's own rule: the answer is a term.

The first run filled 17 of the 31, and the tool took seconds where Lean
takes none. What the suite found, each fixed since:

- **A flaw in how Canonical names the binders of a term it prints.** A
  lambda's binders that are already in scope were renamed one at a time, so
  `x => x1 => r(x, x1)` under an `x` was printed `x1 => x1 => r(x1, x1)`.
  Ten problems were found by the search and refused by bend2 for it. The
  Lean tactic does not meet it: it gives every variable a name with a unique
  number in it. It shows with a front end that sends plain names, as this
  one does. Fixed in the engine's fork, reported upstream
  ([#19](https://github.com/chasenorman/Canonical/issues/19)) and fixed
  there in the release this tool now builds on.
- **The token was searched for.** Canonical goes by size, and `w` written at
  every use of a hypothesis made `Relation_TransGen_trans` 2.1 million steps
  where the Lean tactic's own problem takes this engine 573. With one
  hypothesis of a type that has no value in the context, the defs that take
  one are now given to the search with it applied, and the printer writes it
  back (`src/trim.ts`): 18,652 steps.
- **Every hole was given Bend's equality**, its rewrite and the three
  `Equal` lemmas, also a hole whose problem names no equality: each is one
  more choice wherever a type is wanted. They are now left out when nothing
  names them, and the quantities too: 497 steps.
- **A lambda's variable was used once.** `powerset_mono` needs one twice.
  bend2 takes `+a => ..` for a variable of data whatever the function type
  says: the search may now use such a variable again, and a term bend2
  refuses for it is written with the `+`.
- **The learned heuristic was off.** It is on in the Lean tactic, and
  `Eq_congr` is not found within 30 s without it. It is now on here too
  (`--no-ai` turns it off); NNG is the same with and without it.

## What Canonical sees

In full: datatypes with parameters and their constructors (`Nat`, `Bool`,
`List`, `Sigma` and tuples, user types), function types and lambdas, defs
whose bodies are matches, lets and applications (templates too), equality
with `{==}` and rewriting, `Empty`, quantities and kinds where they appear in
types, `Nat` and `String` literals.

By type only, without looking inside: `U32` and `F32` literals and the native
operators on them, `@unsafe` and foreign defs, defs whose bodies rewrite
(other than Base's equality lemmas), and the terms kept whole (equations
between functions, a match or a rewrite inside a term). The search can pass
these around, match a hypothesis against them and give them to lemmas; what
needs computing with them is left to bend2, through `{==}`.

A hole where bend2 infers rather than checks has no goal. Case splits happen
only at holes that are whole statements, on variables bend2 still lets a
`match` scrutinize there.

## Tests

    bun tests/run.ts

fills a copy of every file of `tests/cases/` in place, compares each hole's
status with the expected one, and has bend2 check each filled file once more:
induction on `Nat` and `List`, holes inside a body, a `law`, programs from
examples, a user datatype, a hole in an imported file, a variable used twice,
a split on two variables, an absurd hypothesis, a false goal (not found),
literals of every kind, a template, terms kept whole, a statement about
machine words that needs more than the search finds (not found), equations
proved by rewriting alone, the steps on the hypotheses (`forward`: a clash
of constructors, the fields of an equation, a witness read off the goal's
constructor, a pair opened), and side goals (`side`: a lemma whose equation is
proved after it, the cases of a recursive call, a constructor whose equation
holds by `{==}`), and assumptions that take a token (`world`: the token
applied for the search, a lambda's variable written `+x`, binders renamed
apart, the goal's own premises searched first). `--refine` is run with the model's answers read from a
file (`tests/cases/refine.replies.json`, named by `$CANONICAL_BEND_REPLIES`;
two more cases write theirs: a term long enough that the `--json` report
does not fit a pipe, and a file long enough to be given in part):
an answer that is no term, one bend2 refuses, a partial proof the search
completes, and one that stays partial and is written by `--partial`. No test
calls a model. `bun run typecheck` (after `bun install`) type
checks `src/` against bend2's own types.

    bun tests/linear.ts

checks the engine's counting of uses against bend2's, on the holes of
`tests/linear/` (linear, erased and `+` variables, a lambda's binder, an
erased constructor field, a rewrite, recursive calls). Each hole has an
example no term satisfies, so bend2 judges every term found. Searched without
counting, about a third of the terms are refused by bend2 for their uses;
with counting none must be (a lambda's variable used twice aside, which is
written again as `+x`), and the terms bend2 judged on other grounds without
counting must be found again (further on, in a longer run, if need be:
counting changes the order the search comes to terms in). It is best run
after a change to the search or the printing.

## Credit and license

The search engine is **Canonical** by **Chase Norman** (MIT):
[chasenorman/Canonical](https://github.com/chasenorman/Canonical), built from
the fork [nicolas-abril/Canonical](https://github.com/nicolas-abril/Canonical)
(branch `linearity-v2`: upstream plus the quantities patch and `prove_each`) at the commit pinned
in `engine/Cargo.toml`. **Bend 2** is
[bendlang/bend](https://github.com/bendlang/bend) (Apache-2.0), fetched at the
commit in `vendor/bend2.rev` and not redistributed here. This repository is
MIT, see `LICENSE`.
