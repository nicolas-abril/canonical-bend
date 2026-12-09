# DTTBench with canonical-bend

`suites/dttbench/dttbench.bend`, each problem by itself, the search held to the problem's own
hypotheses and run with no match (`bun suites/run.ts suites/dttbench/dttbench.bend --timeout 10`),
on 2026-12-09, one run, on a laptop (two search threads). Every term was checked by bend2.

| problem | 10 s | seconds | at 60 s |
|---|---|---|---|
| `Eq_symm` | filled | 0.04 |  |
| `Eq_trans` | filled | 0.04 |  |
| `Eq_congrArg` | filled | 0.05 |  |
| `Eq_congr` | not filled |  | not filled |
| `Eq_congrFun` | filled | 0.20 |  |
| `Eq_mp` | filled | 0.04 |  |
| `Nat_zero_le` | filled | 0.05 |  |
| `Nat_succ_le_succ` | filled | 0.06 |  |
| `Nat_le_trans` | filled | 0.05 |  |
| `sSup_inter_le` | filled | 0.31 |  |
| `Iff_refl` | filled | 0.04 |  |
| `Or_elim` | filled | 0.05 |  |
| `False_elim` | filled | 0.03 |  |
| `peirce` | filled | 0.04 |  |
| `PUnit_ext` | filled | 0.06 |  |
| `Exists_imp` | filled | 0.05 |  |
| `powerset_mono` | not filled |  | not filled |
| `Cantor` | filled | 0.79 |  |
| `Relation_TransGen_trans` | filled | 8.42 |  |
| `ReflGen_to_reflTransGen` | filled | 0.24 |  |
| `ReflGen_mono` | filled | 0.09 |  |
| `ReflTransGen_trans` | filled | 0.20 |  |
| `ReflTransGen_head` | filled | 2.84 |  |
| `ReflTransGen_symmetric` | filled | 0.30 |  |
| `TransGen_to_reflTransGen` | not filled |  | filled, 19.6 s |
| `TransGen_trans_left` | filled | 0.27 |  |
| `TransGen_to_self` | filled | 0.07 |  |
| `TransGen_lift` | filled | 2.49 |  |
| `TransGen_swap` | filled | 0.75 |  |
| `ReflTransGen_swap` | filled | 0.29 |  |
| `EqvGen_mono` | not filled |  | not filled |

27 of 31 within 10 s, 28 within 60 s.

Not filled: `Eq_congr` and `EqvGen_mono`, where the search runs out of time, and `powerset_mono`,
whose proof uses a variable bound by a lambda twice: Bend writes that `+a => ..`, and the tool
gives the search every lambda binder for one use only.

The first run filled 17: for ten problems the term bend2 was given was not the term the search
had found. Canonical renames the binders of a lambda that are already in scope, one at a time,
so `x => x1 => r(x, x1)` under an `x` came out as `x1 => x1 => r(x1, x1)`. Fixed in the engine's
fork (the binders of one group are renamed apart from each other too).

## The Lean tactic on the same problems

CanonicalLean v4.34.0 on Lean 4.34.0, the same machine and day: DTTBench's Lean files, one problem
a file, `canonical 10` in place of `canonical_min`. All 31 are found, and all 31 terms check when
put back in the file. A file takes 1.34 to 2.47 s of wall time, of which 1.4 s is Lean loading
the tactic (a file that imports it and proves `True`): the slowest searches are `Eq_congr`
(about 1.1 s) and `EqvGen_mono` (about 0.3 s), two of the four this tool does not fill.
`canonical_min` itself was not run: its pinned version of CanonicalLean has no released build.
