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

## 2026-12-19 Continuation Update (`updates/2026-12-19/`)

**Still `OPEN_PARTIAL`** (no `OMA.solution` or `OMA.disproof`). Highlights added under `updates/2026-12-19/`:
- **`main-r1-r3/` (21 Lean modules, 123 standard-axiom reports)**: unrestricted `≥ 36.907%` (`1 - log_3 2`) pure-choice density (`UpstreamSource.lean`); single-prime gain bound `exp(O(p))` (`Crossing.lean`); mixed-growth + 3-prime local-window termination theorem (`R3Window.lean`); exact prime-count growth thresholds (`≤ 3` primes: `2`; `4` primes: `√2` via quadratic reciprocity; `≥ 5` primes: `1`); `90%` pure-choice density under rises `≤ 3` (`50%` in Lean); `abc`-free sparse radical bound `0.818168...`; ceiling-36 counting exponent `0.26961`.
- **`creative-A/` (4 Lean modules, 13 axiom reports)**: Lean-verified global `2/5`-contraction Lyapunov height `H(a/b) = a · 2^{1_{v_3(b)=1}} / 5^{ω(b)}` (`Geometry.lean`), polynomial-certificate refutation harness (`Certificate.lean`), and 24.38M length-8 congruence exclusions.
- **`creative-D-shadows/` (25 Lean theorems in `Shadows.lean`)**: odd-greedy analogue of the shadow/terminating-approximant barrier (finite prefixes, modular congruences, and denominator square classes cannot certify non-termination).


## 2026-12-20 Core Breakthroughs Update (`updates/2026-12-20/`)

**Still `OPEN_PARTIAL`** (`Erdos282.erdos_282` remains open; all new Lean 4 modules verified with `0 sorry`, `0 admit`, `0 native_decide`, `0 custom axioms`, and standard axioms `[propext, Classical.choice, Quot.sound]` against commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`):
- **`core-transcendence/` (`33` Lean modules, `561` declarations)**:
  - **Complete global algebraic exclusion (`Global.lean`)**: `test_transcendental (ha : Word a) (ht : Test a t) : Transcendental ℚ t` — proves unconditionally that *every* passing word (including unbounded and nonperiodic words) forces a transcendental real growth parameter `t`, completely eliminating `ℚ̄ ∩ ℝ` from `Erdos282.erdos_282`.
  - **Dyadic irrationality measure (`UnitWindows.lean`)**: `RationalWindows.test_dyadic_measure` — excludes Liouville-type parameters at all `2^n` powers on the 8-cycle via the local expansion factor `2^10 · 11^2 · 13^2`.
  - **Kernel-certified ceiling `33` unique collapse & ceiling `35` three-cycle collapse (`Ceiling.lean`, `Triple.lean`)**: `thirty_three_explicit`, `thirty_five_transcendental`, and `unrestricted_round_two`.
  - **Universal `8 ∣ p` eventual-period law (`Period.lean`)**: `test_period_eight` (plus Python exclusion of all 8-cycle starts `b_0 < 2^112` in `experiments/diagonal.py`).
- **`global-automaton/` (`18` declarations in `GlobalUnconditionalCore.lean`)**: universal 2-adic parity alternation and mod-4/mod-8 reflection automaton, doubly-exponential wave denominator exclusion, and universal input step-parity flip `odd_unit_sub_parity`.
- **`synthesis-wave/` (`67` local modules, `885` declarations)** & **`crt-ladder/` (`MonotoneLogLog.lean`, `UncancelledBarrier.lean`, `RiseTwoBounded.lean`)**: single-real `PowerTest` equivalences, complex branch-point derivative bound (`IntersectionBranch.lean`), log-log growth endpoints, and unconditional `a_{i+1} ≤ a_i + 2` boundedness.


## 2026-12-21 5-Lane Core Update (`updates/2026-12-21/`)

**Still `OPEN_PARTIAL`** (`1,663` new audited declarations, `0 sorry`, `0 native_decide`, `0` warnings, standard axioms `[propext, Classical.choice, Quot.sound]`):
- **`ceiling42-and-prime-support/` (`1,395` declarations)**: kernel-certified ceiling `35 → 42` classification (`unrestricted_round_three`, threshold `43`) and universal two-odd-prime (`≥ 1` prime `≡ 3 mod 4`) period-`8m` support theorem (`PrimeSupport.lean`).
- **`periodic-irrationality-and-cycles/` (`200` declarations)**: uniform polynomial irrationality measures and degree-256 integer-polynomial bounds for every eventually periodic word (`Periodic.lean`, `Ramification.lean`), plus Python CRT exclusion `b_0 ≥ 2^120` on cycles 1 and 2.
- **`direct-slices-and-waves/` (`68` declarations)**: direct unconditional upstream termination for `20/21 ≈ 95.24%` of odd `b ≥ 3` on `2/b`, `20/21 ≈ 95.24%` of reduced odd `b > 3` (`61/63 ≈ 96.83%` of all odd `b > 3`) on `3/b`, `16/21 ≈ 76.19%` on `4/b`, sharp 3-step infinite families for all odd numerators `a ≥ 3` (`UpstreamDirectSlices.lean`), and all-word wave transcendence (`GlobalWaveTranscendence.lean`).
- **`atg-witt-jets-and-carries/` (`25` modules, `409` declarations)**: two-jet iterated-derivative valuation lock unified across all 5 ceiling-42 cycles (`Reduction.lean`), addition-carry step-function cancellation (`Moments.lean`), simultaneous Hermite–Padé (`Pade.lean`), and joint wave/derivative transcendence & uniform irrationality measures (`TransJet.lean`, `Discrepancy.lean`).
