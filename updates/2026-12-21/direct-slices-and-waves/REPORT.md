# Unconditional Direct Upstream Slices & Global Wave Transcendence for Erdős Problem #282

**Workspace**: `<workspace>/`  
**Upstream Target**: `FormalConjectures/ErdosProblems/282.lean` (`9097e2f90e66d2f6244209cb1c07f7120d17ec53`)  
**Verification**: `./verify.sh > verify.log 2>&1` (`-DwarningAsError=true`, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`, axioms `⊆ [propext, Classical.choice, Quot.sound]`, **zero** conditional trajectory hypotheses)

---

## 1. Executive Summary & Exact Asymptotic Densities

This lane delivers two unconditional Lean 4 modules targeting `Erdos282.erdos_282` (`Erdos282.greedyUnitFractionRem { n | Odd n } x =ᶠ[atTop] 0`) with **zero** trajectory-shape, ceiling, or periodicity hypotheses:

1. **[`proofs/UpstreamDirectSlices.lean`](proofs/UpstreamDirectSlices.lean)** — Direct unconditional termination criteria and explicit arithmetic slices on `Erdos282.greedyUnitFractionRem { n | Odd n }`:
   - **Master Unconditional 3-Step & 4-Step Divisibility Theorems** (`erdos_282_three_step_master`, `erdos_282_four_step_master`), built on a composable deletion-tracking set invariant `OddAbove L A` (`greedy_step_above`, `next_above_of_lt_two_mul`, `two_mul_lt_next_den`) that automatically guarantees strict monotonicity and disjointness of all chosen odd denominators without reduced-form trajectory hypotheses.
   - **Universal Sharp 3-Step Infinite Coprime Families for Every Odd Numerator `a ≥ 3`** (`erdos_282_odd_three_mod_four_sharp`, `erdos_282_odd_one_mod_four_sharp`, `erdos_282_every_odd_num_sharp_three_step`): attains the sharp theoretical minimum of `3` odd unit fractions required by `odd_num_gt_one_no_two_step` (`rem 0 ≠ 0`, `rem 1 ≠ 0`, `∀ t ≥ 2, rem t = 0`).
   - **Universal Exact 4-Step Infinite Coprime Families for Every 3-Coprime Even Numerator `a ≥ 2`** (`erdos_282_even_two_mod_six_four_step`, `erdos_282_even_four_mod_six_four_step`).
   - **High-Density Arithmetic Slices & Kernel-Verified Residue Counts**:

| Rational Slice | Domain of Odd Denominators `b` | Exact Asymptotic Density | Decimal Density | Exact Step Breakdown | Lean 4 Theorem & Count Certificate |
|---|---|---:|---:|---|---|
| **`x = 2 / b`** | All odd `b ≥ 3` (mod `1260`) | **`600 / 630 = 20 / 21`** | **`95.238095%`** | `2/3` (`66.67%`) in 2 steps (`b = 3` in 4 steps); `2/15` (`13.33%`) in exact 4 steps; `16/105` (`15.24%`) in exact 6 steps | `erdos_282_two_div_odd_slice`, `two_div_odd_covered_count_mod_1260` |
| **`x = 3 / b` (reduced)** | All odd `b > 3` with `3 ∤ b` (mod `630`) | **`200 / 210 = 20 / 21`** | **`95.238095%`** | **`7/10` (`70.00%`) in sharp 3 steps**; `53/210` (`25.24%`) in exact 5 steps | `erdos_282_three_div_reduced_slice`, `three_div_reduced_covered_count_mod_630` |
| **`x = 3 / b` (all odd)** | All odd `b > 3` (mod `630`) | **`305 / 315 = 61 / 63`** | **`96.825397%`** | `1/3` (`33.33%`) in 1 step (`3 ∣ b`); `7/15` (`46.67%`) in sharp 3 steps; `53/315` (`16.83%`) in exact 5 steps | `erdos_282_three_div_odd_slice`, `three_div_odd_covered_count_mod_630` |
| **`x = 4 / b` (`≤ 4` steps)** | All odd `b ≥ 5` (mod `840`) | **`320 / 420 = 16 / 21`** | **`76.190476%`** | `44/105` (`41.90%`) in 2 steps; `12/35` (`34.29%`) in 4 steps | `erdos_282_four_div_four_step_slice`, `four_div_four_step_covered_count_mod_840` |

2. **[`proofs/GlobalWaveTranscendence.lean`](proofs/GlobalWaveTranscendence.lean)** — Unconditional all-word wave transcendence and global equivalences importing `Global`, `Period`, and `GlobalUnconditionalCore`:
   - Global parameter transcendence on `Hits` and global algebraic non-existence: `hits_transcendental`, `no_hits_algebraic` (`∀ a, Word a → ∀ t, IsAlgebraic ℚ t → ¬ Hits a t`), `no_test_algebraic_all`.
   - All-word, all-index scaled wave transcendence (`hits_wave_transcendental`, `all_word_wave_transcendental`, `all_word_hits_wave_transcendental`), wave-power transcendence and irrationality (`hits_wave_power_transcendental`, `all_word_wave_power_irrational`), parameter positive-power transcendence and irrationality (`hits_power_transcendental`, `all_word_hits_power_irrational`, `all_word_test_power_irrational`), non-vanishing of every non-zero rational polynomial on every wave (`hits_wave_aeval_ne_zero`), and transcendence/irrationality of every centered wave residual `wave a i t - (2 * witness a t i + a (i + 1))` (`test_wave_center_residual_transcendental`, `test_wave_center_residual_irrational`).
   - Standalone unconditional equivalences for `Erdos282.erdos_282` (`erdos_282_iff_transcendental_hits`, `erdos_282_iff_transcendental_test`, `erdos_282_iff_transcendental_decoded`) culminating in the fused reduction `erdos_282_iff_transcendental_automaton_period_eight`.

---

## 2. Mathematical Architecture of Direct Upstream Slices

### 2.1 Deletion-Safe Monotone Invariant (`OddAbove`)
In `Erdos282.greedyUnitFractionRem A x t`, each step removes the chosen denominator `d = sInf { n | n ∈ A ∧ 1 / x ≤ n }` from `A`. Rather than tracking explicit finite sets of excluded denominators, we introduce:
```lean
def OddAbove (L : ℕ) (A : Set ℕ) : Prop :=
  (∀ n ∈ A, Odd n) ∧ (∀ n, Odd n → L < n → n ∈ A)
```
Starting from `oddAbove_zero : OddAbove 0 { n | Odd n }`:
- Whenever `Odd d`, `L < d`, and `b ≤ a * d < b + 2 * a`, `sInf_oddAbove_eq` proves `sInf { n | n ∈ A ∧ 1 / (a / b) ≤ n } = d` and `oddAbove_erase` transitions to `OddAbove d (A \ {d})`.
- Whenever `a * d < 2 * b` (automatic for `2 * a ≤ b`, and also valid at boundary rationals `3 / 5` and `4 / 7`), `next_above_of_lt_two_mul` proves `d < d'` for every subsequent candidate `b' ≤ a' * d'`, while `two_mul_lt_next_den` propagates `2 * a' < b'` to all later steps automatically.

### 2.2 Modular State-Machine DAG (Avoiding Degree-16 Polynomial Blowup)
A direct 5-step or 6-step expansion of `3 / (630k + r)` or `2 / (1260k + r)` produces denominators of degree `16` to `32` in `k`. Instead, `UpstreamDirectSlices.lean` factors every multi-step arithmetic slice through a finite directed acyclic graph of degree-1 modular transitions on `OddAbove L A`:
- **`a = 2` (`two_div_two_step_above` + 1-step reduction)**:
  - `b ≡ 1, 3, 5, 9 (mod 12)` (`b > 3`): terminates in `2` steps (`2 / 3` of all odd `b`), with `b = 3` handled in `4` steps (`2/3 = 1/3 + 1/5 + 1/9 + 1/45`, `erdos_282_two_thirds`).
  - `b ≡ 7, 11 (mod 12)`: one greedy step (`d₁ = (b + 3) / 2`) maps `2 / b` to `3 / B₁` with `B₁ = b * d₁` and `3 * d₁ ≤ B₁`, delegating all `84` four-step classes (`b % 60 ∈ {7, 35, 47, 55}`, `erdos_282_two_div_four_step_mod_sixty`) and all `96` six-step classes modulo `1260` directly to the `3 / B` engine.
- **`a = 3` (`three_div_sharp_three_step_above` + `three_div_exact_five_step_above`)**:
  - `B ≡ 0 (mod 3)` (`B > 3`): `3 / (3m) = 1 / m` terminates in `1` step (`1 / 3` of all odd `b`).
  - `B ≡ 1 (mod 6)`: `d₁ = (B + 2) / 3` yields `2 / (B * d₁)` with `(6q + 1)(2q + 1) = 4(3q² + 2q) + 1 ≡ 1 (mod 4)`, terminating in **sharp 3 steps** (`1 / 2` of reduced odd `b`; includes `3 / (12m + 1)` and `3 / (12m + 7)`).
  - `B ≡ 5, 11 (mod 30)`: `d₁ = (B + 4) / 3` yields `4 / B₁` with `B₁ ≡ 7 (mod 8)` and `5 ∣ B₁`, terminating in **sharp 3 steps** (`1 / 5` of reduced odd `b`; total sharp 3-step reduced density `1/2 + 1/5 = 7/10 = 70%`).
  - `B ≡ 23 (mod 30)`, `B % 90 ∈ {29, 47, 59, 77}`, and `B % 630 ∈ {17, 269, 287, 539}`: two steps reach `5 / B₂` with `B₂ % 30 ∈ {11, 21}` (via `4 / B₃` with `B₃ ≡ 9 mod 24`), `B₂ % 30 = 9` (cancelling `3` to `2 / B'` with `B' ≡ 1 mod 4`), or `B₂ % 210 = 119` (via `6 / B₃` with `B₃ % 12 = 11` and `7 ∣ B₃`), terminating in **exact 5 steps** (`53 / 210` of reduced odd `b`).

### 2.3 Remaining Open Residue Classes
- For `3 / b` (reduced, mod `630`), only `10 / 210 = 1 / 21 ≈ 4.762%` of reduced odd classes (`b % 630 ∈ {89, 107, 179, 197, 359, 377, 449, 467, 557, 629}`, all lying in `b % 90 ∈ {17, 89}`) require `≥ 7` steps and split across higher prime divisors (`11, 13, 17, ...`).
- Correspondingly, under `B₁ = b * ((b + 3) / 2)`, `2 / b` (mod `1260`) leaves open only the `30 / 630 = 1 / 21 ≈ 4.762%` preimage classes (`b % 180 ∈ {43, 71, 79, 143, 151, 179}` where `7 ∤ B₁`), which require `≥ 8` steps.

---

## 3. Complete Verification Audit (`verify.log`)

Executed via `./verify.sh 2>&1 | tee verify.log` under `flock /tmp/math-sprint-lean-build.lock` with `-DwarningAsError=true`:

- **Upstream Pin**: `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (`FormalConjectures/ErdosProblems/282.lean` SHA-256 `4533688d6305f09fc60e33202f610d5ccc38b1cfcab7e52619b4f3bd43cae18a`)
- **Forbidden Token Scan**: `0` matches for `sorry`, `admit`, `native_decide`, `sorryAx`, `axiom`, `unsafe`, `implemented_by`
- **Public Declarations Audited (`#check` + `#print axioms`)**: **68** (`21` in `OddGreedy.GlobalWave`, `47` in `OddGreedy.DirectSlices`)
- **Axiom Union**: `['Classical.choice', 'Quot.sound', 'propext']`

### Key Verified Theorems
- **Master Direct Termination (`OddGreedy.DirectSlices`)**:
  - `erdos_282_three_step_master`, `erdos_282_four_step_master`
  - `greedy_two_step_above`, `greedy_three_step_above`, `greedy_four_step_above`
  - `erdos_282_odd_three_mod_four_sharp`, `erdos_282_odd_one_mod_four_sharp`, `erdos_282_every_odd_num_sharp_three_step`
  - `erdos_282_even_four_mod_six_four_step`, `erdos_282_even_two_mod_six_four_step`
  - `erdos_282_three_div_one_mod_six`, `erdos_282_three_div_one_mod_twelve`, `erdos_282_three_div_sharp_three_step`, `erdos_282_three_div_reduced_slice`, `erdos_282_three_div_odd_slice`
  - `erdos_282_two_thirds`, `erdos_282_two_div_four_step_mod_sixty`, `erdos_282_two_div_odd_slice`
  - `erdos_282_four_div_four_step_slice`
  - `threeDivReducedCovered_periodic`, `threeDivOddCovered_periodic`, `twoDivOddCovered_periodic`, `fourDivFourStepCovered_periodic`
  - `three_div_reduced_total_mod_630`, `three_div_sharp_three_step_count_mod_630`, `three_div_reduced_covered_count_mod_630`, `three_div_odd_covered_count_mod_630`, `two_div_odd_covered_count_mod_1260`, `four_div_four_step_covered_count_mod_840`
- **Global All-Word Wave Transcendence & Equivalences (`OddGreedy.GlobalWave`)**:
  - `hits_transcendental`, `no_hits_algebraic`, `no_test_algebraic_all`
  - `hits_wave_transcendental`, `all_word_wave_transcendental`, `all_word_hits_wave_transcendental`
  - `hits_wave_power_transcendental`, `test_wave_power_transcendental`, `hits_power_transcendental`
  - `all_word_hits_power_irrational`, `all_word_test_power_irrational`, `all_word_wave_power_irrational`, `test_wave_irrational`
  - `test_wave_center_residual_transcendental`, `test_wave_center_residual_irrational`, `hits_wave_aeval_ne_zero`
  - `no_hits_of_eventual_period_not_dvd_eight`
  - `erdos_282_iff_transcendental_hits`, `erdos_282_iff_transcendental_test`, `erdos_282_iff_transcendental_decoded`, `erdos_282_iff_transcendental_automaton_period_eight`
