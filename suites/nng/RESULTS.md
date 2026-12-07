# Natural Number Game: results

Measured on 2026-12-07 at commit 5a77087. One line per problem of `nng.bend`.

The Lean column is not the same game: the Lean file states the problems on
Lean's own `Nat`, the tactic may use `simp`, and Lean's library already holds
many of them (41 of its 59 proofs go through `simp`, with lemmas such as
`Nat.add_assoc`, `Nat.succ_mul` and `Nat.pow_add`; its proof of `mul_assoc` is
`simp only [Nat.mul_assoc]`). Here the arithmetic is new defs.

- **Lean**: upstream Canonical's tactic on `NNG-Canonical.lean` (CanonicalLean
  v4.34.0, Lean 4.34.0, `Elab.async false`, the file's own premise lists and
  timeouts: 5 s but for one call). The time is the tactic's, as Lean's
  profiler gives it. `fail` is a call that found no proof here in its time;
  `sorry` is a problem the Lean file leaves unsolved.
- **5 s**: `bun suites/run.ts suites/nng/nng.bend --timeout 5`, on the same
  machine as the Lean column (Apple M4, 10 cores). The time is the hole's,
  bend2's checks included.
- **30 s**: the same with the tool's default time, on other machines of the
  same kind (compare counts with it, not times).

| problem | Lean | 5 s | 30 s |
|---|---|---|---|
| `tutorial_1` | 0.02 s | 0.01 s | 0.01 s |
| `tutorial_2` | 0.38 s | - | - |
| `tutorial_3` | 0.01 s | 0.01 s | 0.01 s |
| `tutorial_4` | 0.01 s | 0.01 s | 0.01 s |
| `tutorial_5` | 0.01 s | 0.01 s | 0.01 s |
| `tutorial_6` | 0.02 s | 0.01 s | 0.01 s |
| `zero_add` | 0.02 s | 0.31 s | 1.02 s |
| `succ_add` | 0.02 s | 1.15 s | 1.15 s |
| `add_comm` | 0.02 s | 0.35 s | 0.34 s |
| `add_assoc` | 0.02 s | 1.69 s | 2.45 s |
| `add_right_comm` | 0.02 s | - | 6.15 s |
| `implication_1` | 0.02 s | 0.03 s | 0.03 s |
| `implication_2` | 0.01 s | 0.04 s | 0.75 s |
| `implication_3` | 0.02 s | 0.03 s | 0.03 s |
| `implication_4` | 0.01 s | 0.03 s | 0.04 s |
| `implication_5` | 0.01 s | 0.03 s | 0.82 s |
| `implication_6` | 0.01 s | 0.03 s | 0.04 s |
| `implication_7` | 0.02 s | 0.02 s | 0.02 s |
| `implication_8` | 0.01 s | 0.03 s | 0.83 s |
| `implication_9` | 0.01 s | 0.03 s | 0.03 s |
| `implication_10` | 0.02 s | 0.06 s | 0.04 s |
| `mul_one` | 0.01 s | 0.02 s | 0.78 s |
| `zero_mul` | 0.02 s | 0.31 s | 0.31 s |
| `succ_mul` | 0.02 s | - | 6.45 s |
| `mul_comm` | 0.02 s | - | - |
| `one_mul` | 0.01 s | 0.32 s | 0.31 s |
| `two_mul` | 0.02 s | 0.09 s | 0.08 s |
| `mul_add` | 0.08 s | 4.70 s | 5.28 s |
| `add_mul` | 0.15 s | - | - |
| `mul_assoc` | 0.02 s | - | - |
| `add_left_comm` | 0.01 s | 1.25 s | 1.59 s |
| `algorithm_1` | 0.02 s | - | - |
| `algorithm_2` | sorry | - | - |
| `algorithm_3` | 0.01 s | - | - |
| `succ_ne_zero` | 0.02 s | - | - |
| `algorithm_4` | 0.02 s | 0.04 s | 0.03 s |
| `algorithm_5` | 0.01 s | 0.01 s | 0.01 s |
| `add_right_cancel` | fail | 1.76 s | 2.29 s |
| `add_left_cancel` | 0.05 s | - | 5.80 s |
| `add_left_eq_self` | 0.02 s | 0.18 s | 0.69 s |
| `add_right_eq_self` | 0.65 s | 0.05 s | 0.06 s |
| `add_right_eq_zero` | 2.04 s | - | - |
| `add_left_eq_zero` | 0.46 s | 0.06 s | 0.58 s |
| `power_1` | 0.02 s | 0.01 s | 0.01 s |
| `power_2` | 0.01 s | 0.01 s | 0.01 s |
| `pow_one` | 0.01 s | 0.02 s | 0.55 s |
| `one_pow` | sorry | - | - |
| `pow_two` | 0.01 s | 0.04 s | 0.04 s |
| `pow_add` | 0.01 s | - | 21.86 s |
| `mul_pow` | sorry | - | - |
| `pow_pow` | 1.10 s | - | - |
| `add_sq` | sorry | - | - |
| `flt` | 0.02 s | 0.03 s | 0.02 s |
| `le_refl` | 0.02 s | - | - |
| `zero_le` | 0.02 s | - | - |
| `le_succ_self` | 0.01 s | - | - |
| `le_trans` | 0.02 s | - | - |
| `le_zero` | fail | - | - |
| `le_antisymm` | sorry | - | - |
| `leq_1` | 0.02 s | 2.45 s | 2.42 s |
| `le_total` | sorry | - | - |
| `succ_le_succ` | 0.02 s | - | - |
| `le_one` | sorry | 0.34 s | 0.35 s |
| `le_two` | sorry | - | - |
| `mul_le_mul_right` | 0.78 s | - | - |
| `mul_left_ne_zero` | 1.04 s | - | - |
| `eq_succ_of_ne_zero` | 2.58 s | 0.33 s | 1.00 s |
| `one_le_of_ne_zero` | fail | 0.33 s | 0.33 s |
| `le_mul_right` | sorry | - | - |
| `mul_right_eq_one` | sorry | - | - |
| `mul_ne_zero` | sorry | - | - |
| `mul_eq_zero` | 0.43 s | - | - |
| `mul_left_cancel` | sorry | - | - |
| `mul_right_eq_self` | 0.03 s | - | 3.61 s |
| **solved** | 59 of 62 | 40 of 74 | 45 of 74 |
