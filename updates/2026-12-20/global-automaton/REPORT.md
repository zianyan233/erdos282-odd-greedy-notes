# Global PowerTest & Unconditional Investigation Report — Erdős Problem #282

**Status**: `OPEN_UNCONDITIONAL_CORE` (no full unconditional proof of `Erdos282.erdos_282` and no rational counterexample found; 18 new **completely unconditional** global `PowerTest` obstruction, rational-exclusion, sharpened equivalence, and direct input-level theorems formally proved and verified in Lean 4 with `0 sorry`, `0 native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]`).

## 1. Outcome on Breakthrough vs. Counterexample Search

1. **Exhaustive & High-Bit Trajectory Scan (`experiments/global_investigation.py`)**:
   - All `18,484` reduced proper fractions `a / b ∈ (0, 1)` with odd denominator `3 ≤ b ≤ 301` were traced up to the `7999`-bit denominator cap:
     - `18,382` terminated strictly below `8000` bits (longest below cap: `125 / 131` in `17` steps).
     - On the `102` trajectories crossing `8000` bits (including Golomb–Stein's classic `2 / 43`, `49 / 53`, `84 / 85`, `98 / 101`, `62 / 113`, `110 / 127`, `49 / 129`, `83 / 131`), **no counterexample or bounded-cycle trap occurred**: e.g., `2 / 43` hits reduced numerator `1` at step `11` (`8213` bits) and terminates at step `12`; all eight inspected high-bit examples reach reduced numerator `1` on the step crossing the bit threshold.
   - Across all `18,382` terminating runs and `48,930` consecutive 3-term blocks, the exact termination step-count parity law `N ≡ a₀ (mod 2)` and the unreduced 2-step mod-4 / mod-8 reflection laws held without exception (`0` violations), **even during initial used-denominator skips** when `x > 1/2` (such as `6 / 7`).
2. **Adversarial Backward CRT / Hensel Periodic-Word Search**:
   - Every periodic unreduced word of period `p` not divisible by `4` (`p = 1, 2, 3, 5, 6, ...`) dies deterministically at backward CRT depth `≤ 3` due to 2-adic reflection.
   - Even period-4 candidates satisfying mod-8 reflection such as `(8, 3, 8, 5)^∞` die at depth `2` (`mod 48`) due to odd-prime quadratic-residue obstructions (`b₀(b₀ + 3) ≡ b₀² ∈ {0, 1} (mod 3)` cannot equal `8 b₁ ≡ 2 (mod 3)` when `3 ∣ b₁ + 8`). The ceiling-16 8-cycle `(8, 11, 16, 13, 16, 11, 8, 13)^∞` survives local CRT mod `6,443,008` (`64` residue classes), confirming why local congruences alone do not kill period-8 words without global scale/transcendence coupling.

## 2. Exact Mathematical Obstructions Discovered at the Core of `Erdos282.erdos_282`

1. **Exact Infinite-Product Representation of the Real `PowerTest` Parameter `t`**:
   On any `Chain a b`, setting `β_i = 2 Q_i b_i` (`Q_0 = 1`, `Q_{i+1} = 2 a_i Q_i^2`) yields the exact quadratic recursion `β_{i+1} = β_i^2 (1 + a_{i+1}/b_i)` and the closed product
   $$Z_i = \frac{t^{2^i}}{Q_i} = 2 b_i \prod_{m=0}^{\infty} \left(1 + \frac{a_{i+m+1}}{b_{i+m}}\right)^{2^{-(m+1)}} = (2 b_i + a_{i+1}) + \frac{2 a_i a_{i+2} - a_{i+1}^2}{4 b_i} + O\!\left(\frac{L_i^3}{b_i^2}\right).$$
2. **Universal 2-Adic Valuation & Mod-4 / Mod-8 Automaton Law (Zero Cancellation Hypotheses)**:
   Absorbing cumulative odd cancellations `G_i = ∏_{j < i} g_j` into unreduced symbols `a_i = G_i u_i`, `b_i = G_i v_i` preserves `v_2(a_i) = v_2(u_i)` and oddness of `b_i`, forcing `v_2(b_i + a_{i+1}) = v_2(a_i)` at every step. Eliminating `b_i, b_{i+1}` modulo `4` and `8` yields **completely independent of `b_i`**:
   - Strict parity alternation `Odd (a_i) ↔ Even (a_{i+1})`;
   - Universal mod-4 reflection `Odd (a_i) → 4 ∣ (a_i + a_{i+2})` (valid even when `a_{i+1} ≡ 2 (mod 4)`);
   - Universal mod-8 reflection `Odd (a_i) → 4 ∣ a_{i+1} → 8 ∣ (a_i + a_{i+2})` (covering both `8 ∣ a_{i+1}` and `a_{i+1} ≡ 4 (mod 8)` because `4 a_i ≡ 4 (mod 8)` for odd `a_i`).
   Iterating mod-4 reflection rules out **every** periodic `Word a` of period `p > 0` with `¬ (4 ∣ p)`.
3. **Doubly-Exponential Wave / Linear-in-`t` Rational Exclusion**:
   Because `nearest(Z_i) = Y_i = 2 b_i + a_{i+1}` gives `Z_i + Y_i > 2 Z_i - 1` while `|Z_i^2 - Y_i^2| ≤ 8 L_i^2`, any rational relation `q Z_i = p` with `8 L_i^2 q + 1 ≤ Z_i` forces `|p - q Y_i| < 1/2`, hence `Z_i = Y_i`, which propagates two steps via `center_next` to force two consecutive even symbols — impossible. This upgrades `Hits.no_small_denominator` (`q ≤ L_i`) at every scale `i` to `q ≤ (Z_i - 1)/(8 L_i^2)` (doubly exponential in `i`, linear in `t` at `i = 0`).
4. **Universal Input Step-Parity Invariant**:
   On `ℚ`, subtracting any odd unit fraction `1/n` from any positive `x` with `Odd x.den` keeps `rem.den` odd and strictly flips `rem.num.natAbs mod 2`. Thus every terminating input `x = u_0 / v_0` terminates in `N ≡ u_0 (mod 2)` steps; no even numerator terminates in 1 step, and no reduced odd numerator `u_0 > 1` terminates in 1 or 2 steps.

## 3. Verified Lean 4 Theorems (`proofs/GlobalUnconditionalCore.lean`)

Verified against upstream `FormalConjectures.ErdosProblems.282` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` via `./verify_global.sh` (`0 sorry`, `0 native_decide`, axioms `⊆ [propext, Classical.choice, Quot.sound]`):

| Theorem | Unconditional Statement Summary |
| --- | --- |
| `OddGreedy.GlobalCore.path_parity_alt` | `Word a → Path a b → ∀ i, Odd (a i) ↔ Even (a (i + 1))` |
| `OddGreedy.GlobalCore.path_mod4_reflect` | `Word a → Path a b → ∀ i, Odd (a i) → 4 ∣ a i + a (i + 2)` |
| `OddGreedy.GlobalCore.path_mod8_reflect` | `Word a → Path a b → ∀ i, Odd (a i) → 4 ∣ a (i + 1) → 8 ∣ a i + a (i + 2)` |
| `OddGreedy.GlobalCore.no_hits_of_period_not_dvd_four` | `Word a → 0 < p → ¬ (4 ∣ p) → (∀ i, a (i + p) = a i) → ∀ t, ¬ Hits a t` |
| `OddGreedy.GlobalCore.no_test_of_period_not_dvd_four` | `Word a → 0 < p → ¬ (4 ∣ p) → (∀ i, a (i + p) = a i) → ∀ t, ¬ Test a t` |
| `OddGreedy.GlobalCore.hits_nearest_wave_alignment` | `nearest (wave a i t) % 4 = (a (i+1) + 2) % 4 ∧ 256 * cap a i ^ 3 + 2 ≤ nearest (wave a i t)` |
| `OddGreedy.GlobalCore.hits_no_wave_denominator` | `(8 * (cap a i)^2 * q + 1 : ℝ) ≤ wave a i t → (q : ℝ) * wave a i t ≠ p` |
| `OddGreedy.GlobalCore.test_no_linear_denominator` | `(8 * (a 0)^2 * q + 1 : ℝ) ≤ t → (q : ℝ) * t ≠ p` |
| `OddGreedy.GlobalCore.no_test_le_2049` | `t ≤ 2049 → ∀ k, Word (symbols t k) → ¬ Test (symbols t k) t` |
| `OddGreedy.GlobalCore.erdos_282_iff_automaton_explicit` | `Erdos282.erdos_282 ↔ ∀ t > max T₀ 2049, ∀ even k ≥ 2 with 256*k^3 + 2 ≤ nearest t, AutomatonWord (symbols t k) → ¬ Test (symbols t k) t` |
| `OddGreedy.GlobalCore.erdos_282_unit_odd` | Unconditional 1-step termination for `1 / b` (`Odd b`, `1 < b`) |
| `OddGreedy.GlobalCore.erdos_282_two_step_master` | Master unconditional 2-step termination whenever `(a * d₁ - b) ∣ b * d₁` (`2 * a ≤ b`) |
| `OddGreedy.GlobalCore.erdos_282_even_pred_mod` | Unconditional 2-step termination for `a / (2*a*k + a - 1)` (`Even a`, `2 ≤ a`, `1 ≤ k`) |
| `OddGreedy.GlobalCore.erdos_282_two_div_one_mod_four` | Unconditional 2-step termination for `2 / (4*k + 1)` (`1 ≤ k`) |
| `OddGreedy.GlobalCore.erdos_282_two_div_three_mod_twelve` | Unconditional 2-step termination for `2 / (12*k + 3)` (`1 ≤ k`) |
| `OddGreedy.GlobalCore.odd_unit_sub_parity` | Universal reduced denominator oddness & numerator parity flip on `x - 1 / n` |
| `OddGreedy.GlobalCore.even_num_no_one_step` | Unconditional 1-step non-termination (`t = 0`) when `Even x.num.natAbs` |
| `OddGreedy.GlobalCore.odd_num_gt_one_no_two_step` | Unconditional 1- & 2-step non-termination (`t = 0, 1`) when `Odd x.num.natAbs` and `1 < x.num.natAbs` |
