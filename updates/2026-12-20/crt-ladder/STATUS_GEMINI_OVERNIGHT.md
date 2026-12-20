# Gemini Direct Lean 4 Breakthrough Suite (`Erdos282.erdos_282` & `Erdos282.erdos_282.variants.sq`)

**Status**: `OPEN_PARTIAL` (upstream conjectures remain open; all 5 local Lean 4 modules compile directly against pinned `FormalConjectures.ErdosProblems.282` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with `0` `sorry`, `0` `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only).

## 1. Odd-Greedy Main Conjecture (`Erdos282.erdos_282`)

1. **`MonotoneLogLog.lean`**
   - `terminates_of_monotone_subloglog`: Nondecreasing numerator tail with `q * (A(i+1) - A(i)) ≤ p * log₂ log₂ A(i)` (`p < q`) forces eventual termination.
   - `terminates_of_monotone_two_step_loglog`: Nondecreasing numerator tail with `q * (A(i+2) - A(i)) ≤ p * log₂ log₂ A(i) + C` (`p < 2 * q`, including `A(i+2) - A(i) ≤ log₂ log₂ A(i) + C`) forces eventual termination.

2. **`UncancelledBarrier.lean`** (removes monotonicity completely)
   - `finite_uncancelled_crt_barrier`: On any finite uncancelled window `[n, n + T]` (allowing arbitrary drops and later cancellations), `k + 1` pairwise coprime odd divisors `> 1` of `b_n` forbid `a` from reaching `a_n + 2 P + 2k + 2` under one-step upward rises `≤ k + 1`.
   - `upstream_bounded_of_uncancelled_subloglog`: Zero tail cancellation (`A_i * B_{i+1} = B_i² + B_i * A_{i+1}`) + `q * (A(i+1) - A(i)) ≤ p * log₂ log₂ A(i) + C` (`p < q`, arbitrary drops allowed) forces bounded numerators.
   - `bounded_of_bounded_uncancelled_runs`: Bounded uncancelled-run lengths (`< R`) + one-step rises `≤ K` explicitly bounds all numerators by `max(a_0, 2 K R) + K R`.

3. **`RiseTwoBounded.lean`** (unconditional boundedness & structural rigidity under rises `≤ 2`, allowing arbitrary drops AND infinitely many cancellations `g_i ≥ 3`)
   - `immortal_prime_ceiling`: Under `∀ i, a(i+1) ≤ a(i) + 2`, any prime `q ∣ b_n` with `a_n < q` persists forever (`∀ k ≥ n, q ∣ b_k`) and permanently caps all future numerators (`∀ k ≥ n, a_k < q`).
   - `linear_prime_support_growth`: Unconditional `2 * 3^n ≤ 2^n * a_0 * 3^{ω(b_n)}` on every surviving trace.
   - `upstream_unconditional_bounded_of_rise_le_two`: **Unconditional numerator boundedness** under `∀ i, A(i+1) ≤ A(i) + 2` (with zero monotonicity, zero 4-prime window hypothesis, and unrestricted cancellations), combining `27^u > 24^u` (`1 - log 2 / log 3 > 1/3`) with elementary mod-6 prime counting and `immortal_prime_ceiling`.
   - `two_step_quadratic_div`, `plus_one_shifted_den`, `absorbing_minus_one_mod`: Exact algebraic factorization `a_i * (b_{i+1} + 1) = (b_i + 1)(b_i + a_i)` showing `b ≡ -1 (mod q)` is an absorbing fixed point across coprime `+ 1` climbs.
   - `bounce_forces_one_mod_four` & `no_double_bounce`: Every local bounce `a_i → a_i + 1 → a_i` forces `(a_i + 1) ≡ 1 (mod 4)` (`4 ∣ a_i`), and **`a_i → a_i + 1 → a_i → a_i + 1` is impossible for every `a_i` on every trace**.

## 2. Square-Greedy Variant (`Erdos282.erdos_282.variants.sq`)

4. **`DyadicFiveDebt.lean`**
   - `dyadic_five_debt`: Exploits `(2z+1)² ≡ 1 (mod 8)` and `(2(2z+1))² ≡ 4 (mod 8)` in `ZMod 8` to upgrade the `p = 2` residue-debt multiplicity from `4 * v₂(L)` (`4` roots) to **`5 * v₂(L) - 1` (`≥ 5` roots in `{v₂(L), v₂(L) - 1}`, `2^{5 v₂(L) - 1} ∣ ∏ n_j`)** whenever `v₂(b) + 3 ≤ 2 * v₂(L)` (active on `1/2` from step 3 onward and on every odd-denominator input touching a multiple of `4`).

5. **`PrimeSquareTopTier.lean`**
   - `top_tier_mod_prime_sq`: Universal **`ZMod (p²)` top-tier isolation theorem** valid for **every** prime `p`: whenever `v_p(b) + 2 ≤ 2 * v_p(L)` (in particular whenever `p ∤ b` and `p ∣ L`), all sub-maximal tiers `v_p(n_j) ≤ v_p(L) - 1` vanish identically modulo `p²`, yielding `p² ∣ ∑_{j ∈ top_p} (L / n_j)²`.
   - `mod_nine_three_copy_rigidity`: In the minimal 3-copy case for `p = 3` (`top_3 = {i₁, i₂, i₃}`), the three cleared mod-9 squares in `{1, 4, 7} ⊂ ZMod 9` can **never** be all equal and can **never** be pairwise distinct.
   - `solitary_pair_completion_mod_prime_sq`: Lifts terminal two-root completion of solitary `p ≡ 3 (mod 4)` records from `ZMod p` to **`ZMod (p²)`** (`p² ∣ (L / n_{k₀})² + (L / n_i)² + (L / n_j)²`).
