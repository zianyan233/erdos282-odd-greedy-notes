# Status: OPEN_PARTIAL

**Erdős Problem #282 (`Erdos282.erdos_282`, Stein's odd greedy conjecture) remains OPEN.**
This repository contains partial structural results, obstructions, Lean 4 formalizations, and computational certificates. No `OMA.solution` or `OMA.disproof` is claimed.

**Research paused (2026-12-19).** See the [pause checkpoint](docs/PAUSE_CHECKPOINT_2026-12-19.md) for the new paper result and finite exact replay. The original problem remains open. Existing Lean verification does not certify the new paper result.

## Scope by Verification Tier

1. **Lean 4 kernel-verified (0 `sorry`, 0 `native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, against `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`)**:
   - Exact uniform window termination cutoff = 15 (`lean/WindowCutoff.lean`: `window_deadline`, `arbitrarily_long_at_sixteen`, `window_cutoff`) and growth restrictions (`bounded_of_unit_rises`, `bounded_of_limits`, `bounded_of_bounded_differences`, `terminates_of_monotone_tail`).
   - Bound-16 infinite-tail forced 8-cycle classification (`8, 11, 16, 13, 16, 11, 8, 13`, zero cancellations) and exact denominator periodicity spectrum `4 ∤ M, 11 ∤ M, 13 ∤ M` (`lean/forced_word.lean`, `lean/upstream.lean`, `lean/framework_core.lean`, `lean/eleven.lean`).
   - Core prime-power valuation-ratchet lemmas (`lean/growth_core.lean`, `lean/r2_barrier.lean`, `lean/r2_mass.lean`), integral-return counterfamily `b = 3533 + 3221504k` (`lean/r2_integral.lean`), and exact trace reformulation (`lean/Bridge.lean`, `lean/Code13.lean`).
2. **Exact Python computational certificates**:
   - Extension of the unique-tail 8-cycle classification from ceiling 16 through 33 (with two additional profinitely realizable words appearing at 34), critical-point pullbacks, and 13-adic tree checks (`verification/experiments/`).
3. **Paper proofs (not Lean-formalized)**:
   - Dual-weight valuation-ratchet growth theorems (Theorems A–C: for rises `≤ 3`, unbounded numerators require `limsup g_i / a_i^{2/3} ≥ (9/2)^{2/3}`, so `a_{i+1} ≥ a_i^{1/3}` at high values forces boundedness; dominant-prime factorization below exponent `16/(9 + √129) ≈ 0.785939`, with every-late-step version conditional on external `abc` Theorem B).
   - Adelic escape bound `O(X^{log 2 / log 13}) ≈ O(X^{0.27024})` for ceiling 31, and scaling audit of Arithmetic Tensor Geometry (`docs/THEORY_REPORT_R2.md`).
