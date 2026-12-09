# DTTBench with canonical-bend

`suites/dttbench/dttbench.bend`, each problem by itself, the search held to the problem's own
hypotheses and run with no match (`bun suites/run.ts suites/dttbench/dttbench.bend --timeout 10`),
on 2026-12-09, one run, on a laptop (two search threads). Every term was checked by bend2.

| problem | result | seconds | search steps |
|---|---|---|---|
| `Eq_symm` | filled | 0.05 | 1650 |
| `Eq_trans` | filled | 0.03 | 1243 |
| `Eq_congrArg` | filled | 0.04 | 3979 |
| `Eq_congr` | filled | 1.08 | 446405 |
| `Eq_congrFun` | filled | 0.07 | 7685 |
| `Eq_mp` | filled | 0.03 | 245 |
| `Nat_zero_le` | filled | 0.04 | 904 |
| `Nat_succ_le_succ` | filled | 0.05 | 3256 |
| `Nat_le_trans` | filled | 0.05 | 916 |
| `sSup_inter_le` | filled | 0.05 | 2344 |
| `Iff_refl` | filled | 0.03 | 5 |
| `Or_elim` | filled | 0.04 | 3529 |
| `False_elim` | filled | 0.04 | 114 |
| `peirce` | filled | 0.04 | 437 |
| `PUnit_ext` | filled | 0.03 | 433 |
| `Exists_imp` | filled | 0.04 | 736 |
| `powerset_mono` | filled | 0.04 | 17 |
| `Cantor` | filled | 0.05 | 5543 |
| `Relation_TransGen_trans` | filled | 0.05 | 3721 |
| `ReflGen_to_reflTransGen` | filled | 0.05 | 2093 |
| `ReflGen_mono` | filled | 0.05 | 2904 |
| `ReflTransGen_trans` | filled | 0.07 | 2895 |
| `ReflTransGen_head` | filled | 0.06 | 2389 |
| `ReflTransGen_symmetric` | filled | 0.06 | 3875 |
| `TransGen_to_reflTransGen` | filled | 0.06 | 1555 |
| `TransGen_trans_left` | filled | 0.05 | 2564 |
| `TransGen_to_self` | filled | 0.05 | 4102 |
| `TransGen_lift` | filled | 0.05 | 2759 |
| `TransGen_swap` | filled | 0.06 | 3021 |
| `ReflTransGen_swap` | filled | 0.05 | 3262 |
| `EqvGen_mono` | filled | 0.83 | 274455 |

31 of 31 within 10 s: median 0.05 s, slowest 1.08 s.

## The Lean tactic on the same problems

CanonicalLean v4.34.0 on Lean 4.34.0, the same machine and day: DTTBench's Lean files, one problem
a file, `canonical 10` in place of `canonical_min`. All 31 are found, and all 31 terms check when
put back in the file. A file takes 1.34 to 2.47 s of wall time, of which 1.4 s is Lean loading
the tactic (a file that imports it and proves `True`): its slowest searches are `Eq_congr`
(about 1.1 s) and `EqvGen_mono` (about 0.3 s), as here. `canonical_min` itself was not run: its
pinned version of CanonicalLean has no released build.

## How it got here

| | filled at 10 s | `Relation_TransGen_trans`, steps |
|---|---|---|
| first run | 17 | found, refused by bend2 |
| binders renamed apart in the engine's output | 27 | 2,123,088 |
| the token applied for the search (`src/trim.ts`) | | 18,652 |
| no equality symbols where nothing names one | 29 | 497 |
| a variable used twice written `+x` | 30 | |
| the learned heuristic on, as in Lean | 31 | |

The Lean tactic's own export of `Relation_TransGen_trans` takes this engine 573 steps.
