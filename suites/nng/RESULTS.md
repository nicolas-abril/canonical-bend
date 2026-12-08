# Natural Number Game: results

Measured on 2026-12-08, with rewriting (`src/simp.ts`), the steps on the hypotheses (`src/forward.ts`) and side goals. One line per problem of `nng.bend`.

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
- **5 s**: `bun suites/run.ts suites/nng/nng.bend --timeout 5`, on machines of
  the same kind as the Lean column's (Apple M4, 10 cores). The time is the
  hole's, bend2's checks included.
- **30 s**: the same with the tool's default time.

| problem | Lean | 5 s | 30 s |
|---|---|---|---|
| `tutorial_1` | 0.02 s | 0.01 s | 0.01 s |
| `tutorial_2` | 0.38 s | 0.02 s | 0.02 s |
| `tutorial_3` | 0.01 s | 0.01 s | 0.02 s |
| `tutorial_4` | 0.01 s | 0.01 s | 0.01 s |
| `tutorial_5` | 0.01 s | 0.01 s | 0.01 s |
| `tutorial_6` | 0.02 s | 0.01 s | 0.01 s |
| `zero_add` | 0.02 s | 0.03 s | 0.03 s |
| `succ_add` | 0.02 s | 0.05 s | 0.06 s |
| `add_comm` | 0.02 s | 0.03 s | 0.03 s |
| `add_assoc` | 0.02 s | 0.06 s | 0.06 s |
| `add_right_comm` | 0.02 s | 0.02 s | 0.02 s |
| `implication_1` | 0.02 s | 0.02 s | 0.02 s |
| `implication_2` | 0.01 s | 0.81 s | 0.51 s |
| `implication_3` | 0.02 s | 0.13 s | 0.14 s |
| `implication_4` | 0.01 s | 0.03 s | 0.03 s |
| `implication_5` | 0.01 s | 0.02 s | 0.02 s |
| `implication_6` | 0.01 s | 0.05 s | 0.05 s |
| `implication_7` | 0.02 s | 0.70 s | 0.41 s |
| `implication_8` | 0.01 s | 0.01 s | 0.02 s |
| `implication_9` | 0.01 s | 0.02 s | 0.01 s |
| `implication_10` | 0.02 s | 0.04 s | 0.03 s |
| `mul_one` | 0.01 s | 0.02 s | 0.02 s |
| `zero_mul` | 0.02 s | 0.03 s | 0.03 s |
| `succ_mul` | 0.02 s | 0.08 s | 0.08 s |
| `mul_comm` | 0.02 s | 0.03 s | 0.03 s |
| `one_mul` | 0.01 s | 0.02 s | 0.02 s |
| `two_mul` | 0.02 s | 0.77 s | 0.49 s |
| `mul_add` | 0.08 s | 0.06 s | 0.07 s |
| `add_mul` | 0.15 s | 0.02 s | 0.02 s |
| `mul_assoc` | 0.02 s | 0.07 s | 0.06 s |
| `add_left_comm` | 0.01 s | 0.10 s | 0.11 s |
| `algorithm_1` | 0.02 s | 0.02 s | 0.02 s |
| `algorithm_2` | sorry | 0.03 s | 0.03 s |
| `algorithm_3` | 0.01 s | 0.06 s | 0.05 s |
| `succ_ne_zero` | 0.02 s | 0.02 s | 0.02 s |
| `algorithm_4` | 0.02 s | 0.75 s | 0.46 s |
| `algorithm_5` | 0.01 s | 0.02 s | 0.02 s |
| `add_right_cancel` | fail | 1.85 s | 1.53 s |
| `add_left_cancel` | 0.05 s | 3.00 s | 2.99 s |
| `add_left_eq_self` | 0.02 s | 1.22 s | 0.92 s |
| `add_right_eq_self` | 0.65 s | 2.09 s | 0.27 s |
| `add_right_eq_zero` | 2.04 s | 0.04 s | 0.05 s |
| `add_left_eq_zero` | 0.46 s | 0.06 s | 0.05 s |
| `power_1` | 0.02 s | 0.02 s | 0.01 s |
| `power_2` | 0.01 s | 0.02 s | 0.01 s |
| `pow_one` | 0.01 s | 0.03 s | 0.03 s |
| `one_pow` | sorry | 0.04 s | 0.04 s |
| `pow_two` | 0.01 s | 0.03 s | 0.03 s |
| `pow_add` | 0.01 s | 0.33 s | 0.30 s |
| `mul_pow` | sorry | 0.21 s | 0.25 s |
| `pow_pow` | 1.10 s | 0.12 s | 0.11 s |
| `add_sq` | sorry | - | - |
| `flt` | 0.02 s | 0.31 s | 0.28 s |
| `le_refl` | 0.02 s | 0.06 s | 0.05 s |
| `zero_le` | 0.02 s | 1.04 s | 0.74 s |
| `le_succ_self` | 0.01 s | 0.05 s | 0.06 s |
| `le_trans` | 0.02 s | 0.65 s | 0.65 s |
| `le_zero` | fail | 0.06 s | 0.06 s |
| `le_antisymm` | sorry | - | - |
| `leq_1` | 0.02 s | 0.15 s | 0.16 s |
| `le_total` | sorry | - | - |
| `succ_le_succ` | 0.02 s | 0.67 s | 0.70 s |
| `le_one` | sorry | 1.05 s | 1.08 s |
| `le_two` | sorry | - | - |
| `mul_le_mul_right` | 0.78 s | 0.35 s | 0.37 s |
| `mul_left_ne_zero` | 1.04 s | 0.05 s | 0.06 s |
| `eq_succ_of_ne_zero` | 2.58 s | 0.85 s | 0.57 s |
| `one_le_of_ne_zero` | fail | 0.17 s | 0.17 s |
| `le_mul_right` | sorry | - | - |
| `mul_right_eq_one` | sorry | 2.18 s | 1.91 s |
| `mul_ne_zero` | sorry | 0.55 s | 0.56 s |
| `mul_eq_zero` | 0.43 s | 0.06 s | 0.06 s |
| `mul_left_cancel` | sorry | - | - |
| `mul_right_eq_self` | 0.03 s | 0.86 s | 0.91 s |
| **solved** | 59 of 62 | 68 of 74 | 68 of 74 |

With `--refine` (a language model writes a partial proof for a hole the search leaves, see the README), run once on 2026-12-08 with `claude-opus-5-5`, the six problems with `-` above were all filled, each from the model's first answer, a whole proof that bend2 accepts: `add_sq` in 49 s, `le_antisymm` 28 s, `le_total` 25 s, `le_two` 13 s, `le_mul_right` 16 s, `mul_left_cancel` 24 s (the 5 s of search included). The columns above are without it.
