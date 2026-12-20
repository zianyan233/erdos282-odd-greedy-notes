import IntersectionDecode

/-!
# Global Unconditional Obstructions & Direct Input Theorems for Erdős Problem #282

This module attacks the **unconditional** core of `Erdos282.erdos_282` (Stein's
odd-greedy conjecture) with **zero trajectory-shape hypotheses** (no monotonicity,
no rise cap, no numerator prime-count cap, no cancellation cap):

1. **Universal Dyadic Automaton & Mod-4 / Mod-8 Reflection Laws** on `OddGreedy.PowerTest`:
   - Every surviving unreduced path / `PowerTest` word strictly alternates parity
     (`Odd (a i) ↔ Even (a (i+1))`), satisfies `2 ≤ a i` (`3 ≤ a i` at odd steps),
     and obeys universal 2-step reflection modulo 4 (`Odd (a i) → 4 ∣ a i + a (i+2)`)
     and modulo 8 (`Odd (a i) → 4 ∣ a (i+1) → 8 ∣ a i + a (i+2)`).
   - **Complete Non-Multiple-of-4 Period Exclusion**: Every periodic `Word a` of period
     `p > 0` with `¬ (4 ∣ p)` (all odd periods `1, 3, 5, ...` and all `2 mod 4` periods
     `2, 6, 10, ...`) has **zero** real solutions (`∀ t, ¬ Hits a t` and `∀ t, ¬ Test a t`).
2. **Linear-in-Scale / Doubly-Exponential Wave Denominator Exclusion**:
   - Upgrades `Hits.no_small_denominator` (`q ≤ cap a i`) at every index `i` to
     `(8 * (cap a i)^2 * q + 1 : ℝ) ≤ wave a i t → (q : ℝ) * wave a i t ≠ p`.
3. **Sharpened Unconditional Equivalence (`erdos_282_iff_automaton_explicit`)**:
   - For any arbitrarily large threshold `T₀ : ℝ`, `Erdos282.erdos_282` is unconditionally
     equivalent to `¬ Test (symbols t k) t` restricted to `t > max T₀ 2049`, `2 ≤ k`,
     `Even k`, `256 * k^3 + 2 ≤ nearest t`, and `AutomatonWord (symbols t k)`.
4. **Direct Unconditional Input-Level Theorems on `Erdos282.greedyUnitFractionRem`**:
   - Master 2-step divisibility theorem (`erdos_282_two_step_master`) and infinite
     unconditional terminating families (`1 / b`, `a / (2*a*k + a - 1)` for even `a ≥ 2`,
     `2 / (4*k + 1)`, `2 / (12*k + 3)`).
   - Universal one-step parity flip (`odd_unit_sub_parity`) and exact non-termination
     step-parity obstructions (`even_num_no_one_step`, `odd_num_gt_one_no_two_step`).
-/

namespace OddGreedy.GlobalCore

open Filter Set Erdos282 OddGreedy.PowerTest

noncomputable section

/- ## Section 1. Universal Dyadic & Mod-4 / Mod-8 Automaton Obstructions -/

private lemma odd_sq_mod8 {b : ℕ} (hb : Odd b) : (b * b) % 8 = 1 := by
  have hodd : b % 2 = 1 := Nat.odd_iff.mp hb
  have hcases : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
  rw [Nat.mul_mod]
  rcases hcases with h | h | h | h <;> simp [h]

private lemma odd_quad_two_mod4 {b c : ℕ} (hb : Odd b) (hc : c % 4 = 2) :
    (b * (b + c)) % 4 = 3 := by
  have hodd : b % 2 = 1 := Nat.odd_iff.mp hb
  have hcases : b % 4 = 1 ∨ b % 4 = 3 := by omega
  rw [Nat.mul_mod, Nat.add_mod, hc]
  rcases hcases with h | h <;> simp [h]

/-- Universal strict parity alternation on every unreduced `PowerTest.Path`. -/
theorem path_parity_alt {a b : ℕ → ℕ} (h : Word a) (hp : PowerTest.Path a b) (i : ℕ) :
    Odd (a i) ↔ Even (a (i + 1)) := by
  obtain ⟨d, hd, _, he, _⟩ := hp.label h i
  have hb : b i % 2 = 1 := Nat.odd_iff.mp (hp.odd i)
  have hdm : d % 2 = 1 := Nat.odd_iff.mp hd
  have hm : (a i * d) % 2 = (b i + a (i + 1)) % 2 := congrArg (· % 2) he
  rw [Nat.mul_mod, hdm, Nat.add_mod, hb] at hm
  rw [Nat.odd_iff, Nat.even_iff]
  omega

lemma path_even_alt {a b : ℕ → ℕ} (h : Word a) (hp : PowerTest.Path a b) (i : ℕ) :
    Even (a i) ↔ Odd (a (i + 1)) := by
  have halt := path_parity_alt h hp i
  rw [Nat.odd_iff, Nat.even_iff] at halt ⊢
  omega

/-- Every symbol on an unreduced `PowerTest.Path` is at least `2`. -/
theorem path_two_le {a b : ℕ → ℕ} (h : Word a) (hp : PowerTest.Path a b) (i : ℕ) :
    2 ≤ a i := by
  obtain ⟨d, hd, _, he, _⟩ := hp.label h i
  have ho := Nat.odd_iff.mp (hp.odd i)
  have hdo := Nat.odd_iff.mp hd
  have hi := h.pos i
  have hj := h.pos (i + 1)
  have hk := h.gap i
  by_contra! hn
  have ha1 : a i = 1 := by omega
  rw [ha1, one_mul] at he
  omega

/-- Universal 2-step mod-4 reflection across every odd symbol on any `PowerTest.Path`. -/
theorem path_mod4_reflect {a b : ℕ → ℕ} (h : Word a) (hp : PowerTest.Path a b) (i : ℕ)
    (ho : Odd (a i)) : 4 ∣ a i + a (i + 2) := by
  have he1 : Even (a (i + 1)) := (path_parity_alt h hp i).mp ho
  have he1_mod : a (i + 1) % 4 = 0 ∨ a (i + 1) % 4 = 2 := by
    have := Nat.even_iff.mp he1
    omega
  have ha0 : a i % 4 = 1 ∨ a i % 4 = 3 := by
    have := Nat.odd_iff.mp ho
    omega
  have hb1 : b (i + 1) % 4 = 1 ∨ b (i + 1) % 4 = 3 := by
    have := Nat.odd_iff.mp (hp.odd (i + 1))
    omega
  have hb2 : b (i + 2) % 4 = 1 ∨ b (i + 2) % 4 = 3 := by
    have := Nat.odd_iff.mp (hp.odd (i + 2))
    omega
  have hlaw1 : (a i * b (i + 1)) % 4 = (b i * (b i + a (i + 1))) % 4 :=
    congrArg (· % 4) (hp.law i)
  have hlaw2 : (a (i + 1) * b (i + 2)) % 4 = (b (i + 1) * (b (i + 1) + a (i + 2))) % 4 :=
    congrArg (· % 4) (hp.law (i + 1))
  rw [Nat.dvd_iff_mod_eq_zero]
  rcases he1_mod with h0 | h2
  · have hsq4 : (b i * b i) % 4 = 1 := by
      have h8 := odd_sq_mod8 (hp.odd i)
      omega
    have hr1 : (b i * (b i + a (i + 1))) % 4 = 1 := by
      rw [Nat.mul_add, Nat.add_mod, hsq4, Nat.mul_mod (b i), h0]
      simp
    rw [hr1, Nat.mul_mod] at hlaw1
    rw [Nat.mul_mod, h0, zero_mul, Nat.zero_mod,
        Nat.mul_mod (b (i + 1)), Nat.add_mod (b (i + 1))] at hlaw2
    rcases ha0 with ha | ha <;> rcases hb1 with hb | hb <;>
      (rw [ha, hb] at hlaw1; rw [hb] at hlaw2; omega)
  · have hr1 : (b i * (b i + a (i + 1))) % 4 = 3 := odd_quad_two_mod4 (hp.odd i) h2
    rw [hr1, Nat.mul_mod] at hlaw1
    rw [Nat.mul_mod, h2, Nat.mul_mod (b (i + 1)), Nat.add_mod (b (i + 1))] at hlaw2
    rcases ha0 with ha | ha <;> rcases hb1 with hb | hb <;> rcases hb2 with hb' | hb' <;>
      (rw [ha, hb] at hlaw1; rw [hb, hb'] at hlaw2; omega)

/-- Universal 2-step mod-8 reflection whenever the intermediate even symbol is divisible by `4`. -/
theorem path_mod8_reflect {a b : ℕ → ℕ} (_h : Word a) (hp : PowerTest.Path a b) (i : ℕ)
    (ho : Odd (a i)) (h4 : 4 ∣ a (i + 1)) : 8 ∣ a i + a (i + 2) := by
  have he1_mod : a (i + 1) % 8 = 0 ∨ a (i + 1) % 8 = 4 := by omega
  have ha0 : a i % 8 = 1 ∨ a i % 8 = 3 ∨ a i % 8 = 5 ∨ a i % 8 = 7 := by
    have := Nat.odd_iff.mp ho; omega
  have hb0_odd : b i % 2 = 1 := Nat.odd_iff.mp (hp.odd i)
  have hb1 : b (i + 1) % 8 = 1 ∨ b (i + 1) % 8 = 3 ∨ b (i + 1) % 8 = 5 ∨ b (i + 1) % 8 = 7 := by
    have := Nat.odd_iff.mp (hp.odd (i + 1)); omega
  have hb2_odd : b (i + 2) % 2 = 1 := Nat.odd_iff.mp (hp.odd (i + 2))
  have hsq0 : (b i * b i) % 8 = 1 := odd_sq_mod8 (hp.odd i)
  have hlaw1 : (a i * b (i + 1)) % 8 = (b i * (b i + a (i + 1))) % 8 :=
    congrArg (· % 8) (hp.law i)
  have hlaw2 : (a (i + 1) * b (i + 2)) % 8 = (b (i + 1) * (b (i + 1) + a (i + 2))) % 8 :=
    congrArg (· % 8) (hp.law (i + 1))
  have hmul4_b0 : (b i * a (i + 1)) % 8 = a (i + 1) % 8 := by
    rw [Nat.mul_mod]
    have hb0 : b i % 8 = 1 ∨ b i % 8 = 3 ∨ b i % 8 = 5 ∨ b i % 8 = 7 := by omega
    rcases hb0 with h' | h' | h' | h' <;> rcases he1_mod with e' | e' <;> simp [h', e']
  have hmul4_b2 : (a (i + 1) * b (i + 2)) % 8 = a (i + 1) % 8 := by
    rw [Nat.mul_mod]
    have hb2 : b (i + 2) % 8 = 1 ∨ b (i + 2) % 8 = 3 ∨ b (i + 2) % 8 = 5 ∨ b (i + 2) % 8 = 7 := by
      omega
    rcases hb2 with h' | h' | h' | h' <;> rcases he1_mod with e' | e' <;> simp [h', e']
  rw [Nat.mul_add, Nat.add_mod, hsq0, hmul4_b0] at hlaw1
  rw [hmul4_b2] at hlaw2
  rw [Nat.dvd_iff_mod_eq_zero]
  rcases he1_mod with e0 | e4
  · rw [e0, Nat.mul_mod] at hlaw1
    rw [e0, Nat.mul_mod (b (i + 1)), Nat.add_mod (b (i + 1))] at hlaw2
    rcases ha0 with ha | ha | ha | ha <;> rcases hb1 with hb | hb | hb | hb <;>
      (rw [ha, hb] at hlaw1; rw [hb] at hlaw2; omega)
  · rw [e4, Nat.mul_mod] at hlaw1
    rw [e4, Nat.mul_mod (b (i + 1)), Nat.add_mod (b (i + 1))] at hlaw2
    rcases ha0 with ha | ha | ha | ha <;> rcases hb1 with hb | hb | hb | hb <;>
      (rw [ha, hb] at hlaw1; rw [hb] at hlaw2; omega)

/-- Across `4 * m` steps from an odd symbol, parity and residue modulo `4` are preserved. -/
lemma path_mod4_shift_four {a b : ℕ → ℕ} (h : Word a) (hp : PowerTest.Path a b) (i : ℕ)
    (ho : Odd (a i)) (m : ℕ) :
    Odd (a (i + 4 * m)) ∧ a (i + 4 * m) % 4 = a i % 4 := by
  induction m with
  | zero => simp [ho]
  | succ m ih =>
    obtain ⟨hom, hmod⟩ := ih
    have he1 : Even (a (i + 4 * m + 1)) := (path_parity_alt h hp (i + 4 * m)).mp hom
    have ho2 : Odd (a (i + 4 * m + 2)) := (path_even_alt h hp (i + 4 * m + 1)).mp he1
    have he3 : Even (a (i + 4 * m + 3)) := (path_parity_alt h hp (i + 4 * m + 2)).mp ho2
    have ho4 : Odd (a (i + 4 * m + 4)) := (path_even_alt h hp (i + 4 * m + 3)).mp he3
    have hr1 : 4 ∣ a (i + 4 * m) + a (i + 4 * m + 2) :=
      path_mod4_reflect h hp (i + 4 * m) hom
    have hr2 : 4 ∣ a (i + 4 * m + 2) + a (i + 4 * m + 4) :=
      path_mod4_reflect h hp (i + 4 * m + 2) ho2
    rw [show i + 4 * (m + 1) = i + 4 * m + 4 by ring]
    refine ⟨ho4, ?_⟩
    omega

/-- Parity shift across `k` steps on any `PowerTest.Path`. -/
lemma path_odd_add {a b : ℕ → ℕ} (h : Word a) (hp : PowerTest.Path a b) (i k : ℕ) :
    (a (i + k) + a i + k) % 2 = 0 := by
  induction k with
  | zero =>
    simp only [add_zero]
    omega
  | succ k ih =>
    have halt := path_parity_alt h hp (i + k)
    rw [Nat.odd_iff, Nat.even_iff] at halt
    rw [show i + (k + 1) = i + k + 1 by omega]
    omega

/-- **Complete Periodic Exclusion Theorem (`¬ (4 ∣ p)`)**:
No periodic `Word a` of period `p > 0` with `¬ (4 ∣ p)` admits a `Path`, `Hits`, or `Test`. -/
theorem no_path_of_period_not_dvd_four {a b : ℕ → ℕ} (h : Word a)
    {p : ℕ} (_hp_pos : 0 < p) (hndvd : ¬ (4 ∣ p)) (hper : ∀ i, a (i + p) = a i) :
    ¬ PowerTest.Path a b := by
  intro hp
  by_cases hodd_p : p % 2 = 1
  · have hsh := path_odd_add h hp 0 p
    have hp0 : a p = a 0 := by simpa using hper 0
    rw [zero_add, hp0] at hsh
    omega
  · have hex_odd : ∃ i₀, Odd (a i₀) := by
      by_cases h0 : Odd (a 0)
      · exact ⟨0, h0⟩
      · have he0 : Even (a 0) := Nat.not_odd_iff_even.mp h0
        exact ⟨1, (path_even_alt h hp 0).mp he0⟩
    obtain ⟨i₀, hi₀⟩ := hex_odd
    obtain ⟨hom, hmod⟩ := path_mod4_shift_four h hp i₀ hi₀ (p / 4)
    have hr : 4 ∣ a (i₀ + 4 * (p / 4)) + a (i₀ + 4 * (p / 4) + 2) :=
      path_mod4_reflect h hp (i₀ + 4 * (p / 4)) hom
    have heq : a (i₀ + 4 * (p / 4) + 2) = a i₀ := by
      rw [show i₀ + 4 * (p / 4) + 2 = i₀ + p by omega]
      exact hper i₀
    rw [heq] at hr
    have hio_odd : a i₀ % 2 = 1 := Nat.odd_iff.mp hi₀
    omega

theorem no_hits_of_period_not_dvd_four {a : ℕ → ℕ} (h : Word a)
    {p : ℕ} (hp_pos : 0 < p) (hndvd : ¬ (4 ∣ p)) (hper : ∀ i, a (i + p) = a i) :
    ∀ t : ℝ, ¬ Hits a t := by
  intro t ht
  obtain ⟨b, hc⟩ := Hits.chain h ht
  exact no_path_of_period_not_dvd_four h hp_pos hndvd hper (hc.path h)

theorem no_test_of_period_not_dvd_four {a : ℕ → ℕ} (h : Word a)
    {p : ℕ} (hp_pos : 0 < p) (hndvd : ¬ (4 ∣ p)) (hper : ∀ i, a (i + p) = a i) :
    ∀ t : ℝ, ¬ Test a t := by
  intro t ht
  exact no_hits_of_period_not_dvd_four h hp_pos hndvd hper t ((test_iff h).mp ht)

/-- Universal mod-4 alignment and cubic scale floor for `nearest (wave a i t)`. -/
theorem hits_nearest_wave_alignment {a : ℕ → ℕ} (h : Word a) {t : ℝ} (ht : Hits a t) (i : ℕ) :
    nearest (wave a i t) % 4 = (a (i + 1) + 2) % 4 ∧
      256 * cap a i ^ 3 + 2 ≤ nearest (wave a i t) := by
  obtain ⟨b, hc, he⟩ := ht.realized h
  rw [round_center h ht.1 hc he i]
  have ho : b i % 2 = 1 := Nat.odd_iff.mp (hc.adm i).2.1
  have hb : 128 * cap a i ^ 3 ≤ b i := (hc.adm i).1
  have ha : 2 ≤ a (i + 1) := hc.two h (i + 1)
  omega

/- ## Section 2. Doubly-Exponential Wave & Linear-in-`t` Rational Denominator Exclusion -/

/-- Upgraded rational exclusion at every wave index `i`: excludes all denominators `q`
up to `(wave a i t - 1) / (8 * (cap a i)^2)`, growing doubly exponentially with `i`
and linearly with `t` at `i = 0` (vs. `q ≤ cap a i` in `Hits.no_small_denominator`). -/
theorem hits_no_wave_denominator {a : ℕ → ℕ} (h : Word a) {t : ℝ} (ht : Hits a t)
    (i q p : ℕ) (hq : 0 < q)
    (hs : (8 * (cap a i) ^ 2 * q + 1 : ℝ) ≤ wave a i t) :
    (q : ℝ) * wave a i t ≠ p := by
  intro hp
  obtain ⟨b, hc, he⟩ := ht.realized h
  let Y : ℕ := 2 * b i + a (i + 1)
  have hround : nearest (wave a i t) = Y := round_center h ht.1 hc he i
  have hY_gt : wave a i t - 1 / 2 < (Y : ℝ) := by
    unfold nearest at hround
    have hlt : wave a i t + 1 / 2 < (⌊wave a i t + 1 / 2⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one (wave a i t + 1 / 2)
    rw [hround] at hlt
    linarith
  have hL_pos : 1 ≤ cap a i := (h.pos i).trans_le (h.bound i)
  have ha0 : a i ≤ cap a i := h.bound i
  have ha1 : a (i + 1) + 1 ≤ 2 * cap a i := by
    have hg0 : a (i + 1) < 2 * a i := h.gap i
    omega
  have ha2 : a (i + 2) + 1 ≤ 4 * cap a i := by
    have hg1 : a (i + 2) < 2 * a (i + 1) := h.gap (i + 1)
    omega
  have hK_up : 2 * (a i : ℝ) * a (i + 2) - (a (i + 1) : ℝ) ^ 2 ≤ 8 * (cap a i : ℝ) ^ 2 - 1 := by
    have h1 : (a i : ℝ) ≤ cap a i := by exact_mod_cast ha0
    have h2 : (a (i + 2) : ℝ) ≤ 4 * (cap a i : ℝ) - 1 := by
      have : (a (i + 2) : ℝ) + 1 ≤ 4 * (cap a i : ℝ) := by exact_mod_cast ha2
      linarith
    have h3 : (1 : ℝ) ≤ cap a i := by exact_mod_cast hL_pos
    have h4 : (0 : ℝ) ≤ a i := by positivity
    have h5 : (0 : ℝ) ≤ a (i + 2) := by positivity
    nlinarith [sq_nonneg (a (i + 1) : ℝ)]
  have hK_dn : (a (i + 1) : ℝ) ^ 2 - 2 * (a i : ℝ) * a (i + 2) ≤ 8 * (cap a i : ℝ) ^ 2 - 1 := by
    have h1 : (a (i + 1) : ℝ) ≤ 2 * (cap a i : ℝ) - 1 := by
      have : (a (i + 1) : ℝ) + 1 ≤ 2 * (cap a i : ℝ) := by exact_mod_cast ha1
      linarith
    have h3 : (1 : ℝ) ≤ cap a i := by exact_mod_cast hL_pos
    have h4 : (0 : ℝ) ≤ (a i : ℝ) * a (i + 2) := by positivity
    have h5 : (0 : ℝ) ≤ a (i + 1) := by positivity
    nlinarith
  have hsq_id : square a i (b i) =
      (Y : ℝ) ^ 2 + 2 * (a i : ℝ) * a (i + 2) - (a (i + 1) : ℝ) ^ 2 := by
    unfold square Y
    push_cast
    ring
  have he_abs := abs_le.mp (he i)
  rw [hsq_id] at he_abs
  have hdiff : |wave a i t ^ 2 - (Y : ℝ) ^ 2| ≤ 8 * (cap a i : ℝ) ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [he_abs.1, he_abs.2]
  have hsum_pos : 0 < wave a i t + (Y : ℝ) := by
    have hZ1 : (1 : ℝ) ≤ wave a i t := by
      calc (1 : ℝ) ≤ 8 * (cap a i : ℝ) ^ 2 * q + 1 := by
             have : (0 : ℝ) ≤ 8 * (cap a i : ℝ) ^ 2 * q := by positivity
             linarith
        _ ≤ wave a i t := by exact_mod_cast hs
    have hY0 : (0 : ℝ) ≤ Y := by positivity
    linarith
  have hmul : 2 * |(p : ℝ) - (q : ℝ) * (Y : ℝ)| * (wave a i t + (Y : ℝ)) <
      1 * (wave a i t + (Y : ℝ)) := by
    have hrew : (p : ℝ) - (q : ℝ) * (Y : ℝ) = (q : ℝ) * (wave a i t - (Y : ℝ)) := by
      rw [← hp]; ring
    rw [hrew, abs_mul, abs_of_pos (by exact_mod_cast hq : (0 : ℝ) < q)]
    have hprod : |wave a i t - (Y : ℝ)| * (wave a i t + (Y : ℝ)) =
        |wave a i t ^ 2 - (Y : ℝ) ^ 2| := by
      rw [← abs_of_pos hsum_pos, ← abs_mul, mul_comm (wave a i t - (Y : ℝ)), ← sq_sub_sq]
    have hs_r : 8 * (cap a i : ℝ) ^ 2 * q + 1 ≤ wave a i t := by exact_mod_cast hs
    calc
      2 * ((q : ℝ) * |wave a i t - (Y : ℝ)|) * (wave a i t + (Y : ℝ))
          = 2 * (q : ℝ) * (|wave a i t - (Y : ℝ)| * (wave a i t + (Y : ℝ))) := by ring
      _ = 2 * (q : ℝ) * |wave a i t ^ 2 - (Y : ℝ) ^ 2| := by rw [hprod]
      _ ≤ 2 * (q : ℝ) * (8 * (cap a i : ℝ) ^ 2) := by gcongr
      _ = 2 * (8 * (cap a i : ℝ) ^ 2 * q + 1) - 2 := by ring
      _ ≤ 2 * wave a i t - 2 := by linarith
      _ < 1 * (wave a i t + (Y : ℝ)) := by linarith
  have habs_lt : 2 * |(p : ℝ) - (q : ℝ) * (Y : ℝ)| < 1 :=
    lt_of_mul_lt_mul_right hmul hsum_pos.le
  have habs_half : |(p : ℝ) - (q : ℝ) * (Y : ℝ)| < 1 / 2 := by linarith
  rw [abs_lt] at habs_half
  have hp1 : 2 * (q * Y) < 2 * p + 1 := by
    have : (2 * (q * Y) : ℝ) < (2 * p + 1 : ℕ) := by push_cast; linarith [habs_half.1]
    exact_mod_cast this
  have hp2 : 2 * p < 2 * (q * Y) + 1 := by
    have : (2 * p : ℝ) < (2 * (q * Y) + 1 : ℕ) := by push_cast; linarith [habs_half.2]
    exact_mod_cast this
  have hp_eq : p = q * Y := by omega
  have hZ : wave a i t = 2 * b i + (a (i + 1) : ℝ) := by
    apply mul_left_cancel₀ (show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne')
    rw [hp, hp_eq]
    unfold Y
    push_cast
    ring
  have ⟨hd, hn⟩ := center_next h ht.1 hc he i hZ
  have hd' := (center_next h ht.1 hc he (i + 1) hn).1
  have hb := hd.trans (hc.adm (i + 1)).2.2
  have ho := Nat.odd_iff.mp (hc.adm (i + 1)).2.1
  omega

/-- Linear-in-`t` rational denominator exclusion at `i = 0` for `Test a t`. -/
theorem test_no_linear_denominator {a : ℕ → ℕ} (h : Word a) {t : ℝ} (ht : Test a t)
    (q p : ℕ) (hq : 0 < q) (hs : (8 * (a 0) ^ 2 * q + 1 : ℝ) ≤ t) :
    (q : ℝ) * t ≠ p := by
  have hhits : Hits a t := (test_iff h).mp ht
  have hs0 : (8 * (cap a 0) ^ 2 * q + 1 : ℝ) ≤ wave a 0 t := by
    simpa [cap, wave_zero] using hs
  simpa [wave_zero] using hits_no_wave_denominator h hhits 0 q p hq hs0

/- ## Section 3. Sharpened Unconditional Automaton Equivalence for `Erdos282.erdos_282` -/

/-- All unconditional structural invariants forced on an even-start `PowerTest` word. -/
structure AutomatonWord (a : ℕ → ℕ) : Prop where
  word : Word a
  two_le : ∀ i, 2 ≤ a i
  even_step : ∀ i, Even (a (2 * i))
  odd_step : ∀ i, Odd (a (2 * i + 1))
  mod4_odd : ∀ i, 4 ∣ a (2 * i + 1) + a (2 * i + 3)
  mod8_odd : ∀ i, 4 ∣ a (2 * i + 2) → 8 ∣ a (2 * i + 1) + a (2 * i + 3)

/-- No real parameter `t ≤ 2049` passes `Test (symbols t k) t` for any `k`. -/
theorem no_test_le_2049 {t : ℝ} (ht_le : t ≤ 2049) (k : ℕ)
    (hw : Word (symbols t k)) : ¬ Test (symbols t k) t := by
  intro ht
  have hhits : Hits (symbols t k) t := (test_iff hw).mp ht
  obtain ⟨b, hc, _⟩ := hhits.realized hw
  have hk2 : 2 ≤ symbols t k 0 := hc.two hw 0
  have hk_cube : 8 ≤ (cap (symbols t k) 0) ^ 3 := by
    unfold cap
    simp only [pow_zero, one_mul]
    calc 8 = 2 ^ 3 := by decide
      _ ≤ (symbols t k 0) ^ 3 := Nat.pow_le_pow_left hk2 3
  have halign := (hits_nearest_wave_alignment hw hhits 0).2
  rw [wave_zero] at halign
  have h2050 : (2050 : ℝ) ≤ nearest t := by
    exact_mod_cast (show 2050 ≤ nearest t by omega)
  have hnear_le : (nearest t : ℝ) ≤ t + 1 / 2 := by
    unfold nearest
    exact Nat.floor_le (by linarith [hhits.1])
  linarith

private lemma chain_shift {a b : ℕ → ℕ} (h : Word a) (hc : Chain a b) (s : ℕ) :
    Chain (fun i => a (s + i)) (fun i => b (s + i)) := by
  refine ⟨fun i => ?_, fun i => hc.law (s + i)⟩
  refine ⟨?_, (hc.adm (s + i)).2.1, ?_⟩
  · have hcap : cap (fun j => a (s + j)) i ≤ cap a (s + i) := by
      unfold cap
      have hbs : a s ≤ 2 ^ s * a 0 := h.bound s
      calc 2 ^ i * a s ≤ 2 ^ i * (2 ^ s * a 0) := Nat.mul_le_mul_left _ hbs
        _ = 2 ^ (s + i) * a 0 := by rw [pow_add]; ring
    have hpow : cap (fun j => a (s + j)) i ^ 3 ≤ cap a (s + i) ^ 3 :=
      Nat.pow_le_pow_left hcap 3
    exact (Nat.mul_le_mul_left 128 hpow).trans (hc.adm (s + i)).1
  · simpa [Nat.add_assoc] using (hc.adm (s + i)).2.2

private lemma chain_two_pow_le {a b : ℕ → ℕ} (h : Word a) (hc : Chain a b) (s : ℕ) :
    2 ^ s ≤ b s := by
  induction s with
  | zero =>
    have := (hc.adm 0).2.1
    have := Nat.odd_iff.mp this
    omega
  | succ s ih =>
    have hlarge : 2 * a s < b s := hc.large h s
    have hpos1 : 0 < a (s + 1) := h.pos (s + 1)
    have hpos0 : 0 < a s := h.pos s
    have hlaw := hc.law s
    have h2b : 2 * b s < b (s + 1) := by nlinarith
    rw [pow_succ]
    omega

private lemma wave_shift {a : ℕ → ℕ} (h : Word a) (t : ℝ) (s i : ℕ) :
    wave (fun j => a (s + j)) i (wave a s t) = wave a (s + i) t := by
  induction i with
  | zero => simp [wave_zero]
  | succ i ih =>
    have hw' : Word (fun j => a (s + j)) := ⟨fun j => h.pos _, fun j => h.gap _⟩
    have ha_pos : (2 : ℝ) * a (s + i) ≠ 0 := by
      have := h.pos (s + i)
      positivity
    apply mul_left_cancel₀ ha_pos
    have hsq1 := hw'.squaring i (wave a s t)
    have hsq2 := h.squaring (s + i) t
    rw [ih] at hsq1
    exact hsq1.symm.trans hsq2

private lemma path_automaton_of_even_zero {a b : ℕ → ℕ} (h : Word a) (hp : PowerTest.Path a b)
    (he0 : Even (a 0)) : AutomatonWord a := by
  have heo : ∀ i, Even (a (2 * i)) ∧ Odd (a (2 * i + 1)) := by
    intro i
    induction i with
    | zero =>
      exact ⟨he0, (path_even_alt h hp 0).mp he0⟩
    | succ i ih =>
      have he2 : Even (a (2 * i + 2)) := (path_parity_alt h hp (2 * i + 1)).mp ih.2
      have ho3 : Odd (a (2 * i + 3)) := (path_even_alt h hp (2 * i + 2)).mp he2
      simpa [Nat.mul_add] using And.intro he2 ho3
  refine ⟨h, path_two_le h hp, fun i => (heo i).1, fun i => (heo i).2, ?_, ?_⟩
  · intro i
    simpa [Nat.add_assoc] using path_mod4_reflect h hp (2 * i + 1) (heo i).2
  · intro i h4
    simpa [Nat.add_assoc] using path_mod8_reflect h hp (2 * i + 1) (heo i).2 h4

/-- **Sharpened Unconditional Equivalence for `Erdos282.erdos_282`**:
For any arbitrarily large threshold `T₀ : ℝ`, `Erdos282.erdos_282` holds if and only if
no `t > max T₀ 2049` and even `k ≥ 2` with `256 * k^3 + 2 ≤ nearest t` and
`AutomatonWord (symbols t k)` satisfies `Test (symbols t k) t`. -/
theorem erdos_282_iff_automaton_explicit (T₀ : ℝ) :
    (type_of% @Erdos282.erdos_282) ↔
    ∀ t : ℝ, max T₀ 2049 < t →
      ∀ k : ℕ, 2 ≤ k → Even k → 256 * k ^ 3 + 2 ≤ nearest t →
        AutomatonWord (symbols t k) → ¬ Test (symbols t k) t := by
  rw [unrestricted]
  constructor
  · intro H t _ k _ _ _ hauto htest
    exact H _ hauto.word t ((test_iff hauto.word).mp htest)
  · intro H a h t ht
    obtain ⟨b, hc, he⟩ := ht.realized h
    let s₀ : ℕ := ⌊max T₀ 2049⌋₊ + 1
    let s : ℕ := if Even (a s₀) then s₀ else s₀ + 1
    have hs_ge : s₀ ≤ s := by
      dsimp [s]; split_ifs <;> omega
    have he_as : Even (a s) := by
      dsimp [s]
      split_ifs with hes
      · exact hes
      · have ho : Odd (a s₀) := Nat.not_even_iff_odd.mp hes
        exact (path_parity_alt h (hc.path h) s₀).mp ho
    let a' : ℕ → ℕ := fun i => a (s + i)
    let b' : ℕ → ℕ := fun i => b (s + i)
    let t' : ℝ := wave a s t
    have hw' : Word a' := ⟨fun i => h.pos (s + i), fun i => h.gap (s + i)⟩
    have hc' : Chain a' b' := chain_shift h hc s
    have ht'_nonneg : 0 ≤ t' := by
      dsimp [t']; unfold wave; have := ht.1; positivity
    have hhits' : Hits a' t' := by
      refine ⟨ht'_nonneg, fun i => ⟨b' i, hc'.adm i, ?_⟩⟩
      rw [wave_shift h t s i]
      have hsq : square a' i (b' i) = square a (s + i) (b (s + i)) := by
        unfold square a' b'
        simp [Nat.add_assoc]
      rw [hsq]
      exact he (s + i)
    have hsym : symbols t' (a' 0) = a' := by
      funext i
      rw [symbols, hhits'.decode_eq hw']
    have hauto' : AutomatonWord a' :=
      path_automaton_of_even_zero hw' (hc'.path hw') he_as
    have hk2 : 2 ≤ a' 0 := hc'.two hw' 0
    have halign := (hits_nearest_wave_alignment hw' hhits' 0).2
    rw [wave_zero] at halign
    have hcap0 : cap a' 0 = a' 0 := by simp [cap]
    rw [hcap0] at halign
    have hbs : s₀ < b s := by
      calc s₀ < 2 ^ s₀ := Nat.lt_two_pow_self
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs_ge
        _ ≤ b s := chain_two_pow_le h hc s
    have hround_s : nearest t' = 2 * b s + a (s + 1) :=
      round_center h ht.1 hc he s
    have ht'_gt : max T₀ 2049 < t' := by
      have hfl : max T₀ 2049 < (s₀ : ℝ) := by
        dsimp [s₀]
        push_cast
        exact Nat.lt_floor_add_one (max T₀ 2049)
      have hnear_le : (nearest t' : ℝ) ≤ t' + 1 / 2 := by
        unfold nearest
        exact Nat.floor_le (by linarith)
      have hbs_r : (s₀ + 1 : ℝ) ≤ b s := by exact_mod_cast hbs
      have hnr_r : (2 * b s + a (s + 1) : ℝ) = nearest t' := by exact_mod_cast hround_s.symm
      have ha_nn : (0 : ℝ) ≤ a (s + 1) := by positivity
      linarith
    have htest' : Test a' t' := (test_iff hw').mpr hhits'
    have hH := H t' ht'_gt (a' 0) hk2 he_as halign
    rw [hsym] at hH
    exact hH hauto' htest'

/- ## Section 4. Direct Unconditional Input-Level Theorems on `Erdos282` -/

private lemma greedy_zero_from (A : Set ℕ) (t : ℕ) :
    greedyUnitFractionRem A 0 t = 0 := by
  unfold greedyUnitFractionRem
  simp

/-- Any `1 / d` with `0 < d` and `d ∈ A` terminates at `t = 0` and stays `0` for all `t`. -/
lemma greedy_unit_mem_eq_zero {A : Set ℕ} {d : ℕ} (hd_pos : 0 < d) (hd_mem : d ∈ A) (t : ℕ) :
    greedyUnitFractionRem A (1 / (d : ℚ)) t = 0 := by
  unfold greedyUnitFractionRem
  have hx_pos : ¬ ((1 : ℚ) / d ≤ 0) := by
    have : (0 : ℚ) < (1 : ℚ) / d := by positivity
    linarith
  rw [if_neg hx_pos]
  let S : Set ℕ := { n | n ∈ A ∧ 1 / (1 / (d : ℚ)) ≤ (n : ℚ) }
  have hdS : d ∈ S := by
    refine ⟨hd_mem, ?_⟩
    rw [one_div_one_div]
  have hsInf : sInf S = d := by
    apply le_antisymm (Nat.sInf_le hdS)
    have hm := (Nat.sInf_mem ⟨d, hdS⟩).2
    rw [one_div_one_div] at hm
    exact_mod_cast hm
  change (match t with
    | 0 => (1 : ℚ) / d - 1 / ((sInf S : ℕ) : ℚ)
    | t + 1 => greedyUnitFractionRem (A \ {sInf S})
        ((1 : ℚ) / d - 1 / ((sInf S : ℕ) : ℚ)) t) = 0
  rw [hsInf, sub_self]
  cases t with
  | zero => rfl
  | succ t => exact greedy_zero_from _ t

/-- **Unconditional 1-Step Family**: `1 / b` terminates for every odd `b ≥ 3`. -/
theorem erdos_282_unit_odd {b : ℕ} (hb_odd : Odd b) (hb_gt : 1 < b) :
    (1 / (b : ℚ)) ∈ Set.Ioo 0 1 ∧
      greedyUnitFractionRem { n | Odd n } (1 / (b : ℚ)) =ᶠ[atTop] 0 := by
  have hb_pos : 0 < b := by omega
  refine ⟨⟨by positivity, ?_⟩, Filter.Eventually.of_forall (fun t =>
    greedy_unit_mem_eq_zero hb_pos hb_odd t)⟩
  rw [div_lt_one (by positivity)]
  exact_mod_cast hb_gt

/-- **Master Unconditional 2-Step Divisibility Criterion**:
Whenever `0 < a`, `2 * a ≤ b`, `Odd b`, and `d₁` is the least odd choice above `b / a`
with `(a * d₁ - b) ∣ b * d₁`, `(a : ℚ) / b` terminates in at most 2 steps (`t ≥ 1`). -/
theorem erdos_282_two_step_master {a b d₁ : ℕ}
    (ha : 0 < a) (h2a : 2 * a ≤ b) (hb_odd : Odd b) (hd₁_odd : Odd d₁)
    (hlo : b < a * d₁) (hhi : a * d₁ < b + 2 * a) (hdvd : (a * d₁ - b) ∣ b * d₁) :
    ((a : ℚ) / b) ∈ Set.Ioo 0 1 ∧
      (∀ t ≥ 1, greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) t = 0) ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) =ᶠ[atTop] 0 := by
  have hb_pos : 0 < b := by omega
  have hd₁_pos : 0 < d₁ := by
    by_contra! h0
    have : d₁ = 0 := by omega
    rw [this, mul_zero] at hlo
    omega
  have hx_ioo : ((a : ℚ) / b) ∈ Set.Ioo 0 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    exact_mod_cast (show a < b by omega)
  let r : ℕ := a * d₁ - b
  have hr_pos : 0 < r := by dsimp [r]; omega
  have hr_lt_b : r < b := by dsimp [r]; omega
  obtain ⟨d₂, hd₂_eq⟩ := hdvd
  have hd₂_pos : 0 < d₂ := by
    by_contra! h0
    have : d₂ = 0 := by omega
    rw [this, mul_zero] at hd₂_eq
    have : 0 < b * d₁ := Nat.mul_pos hb_pos hd₁_pos
    omega
  have hd₂_odd : Odd d₂ := by
    have hprod_odd : Odd (b * d₁) := hb_odd.mul hd₁_odd
    rw [hd₂_eq] at hprod_odd
    exact hprod_odd.of_dvd_nat (dvd_mul_left d₂ r)
  have hd₁_lt_d₂ : d₁ < d₂ := by
    have : r * d₁ < r * d₂ := by
      rw [← hd₂_eq]
      exact Nat.mul_lt_mul_of_pos_right hr_lt_b hd₁_pos
    exact lt_of_mul_lt_mul_left this (Nat.zero_le r)
  let S : Set ℕ := { n | Odd n ∧ 1 / ((a : ℚ) / b) ≤ (n : ℚ) }
  have hd₁S : d₁ ∈ S := by
    refine ⟨hd₁_odd, ?_⟩
    rw [one_div_div, div_le_iff₀ (by positivity)]
    exact_mod_cast (show b ≤ d₁ * a by linarith)
  have hsInf : sInf S = d₁ := by
    apply le_antisymm (Nat.sInf_le hd₁S)
    obtain ⟨hm_odd, hm_ge⟩ := Nat.sInf_mem ⟨d₁, hd₁S⟩
    rw [one_div_div, div_le_iff₀ (by positivity)] at hm_ge
    have hbm : b ≤ sInf S * a := by exact_mod_cast hm_ge
    by_contra! hlt
    have ho1 := Nat.odd_iff.mp hm_odd
    have ho2 := Nat.odd_iff.mp hd₁_odd
    have hle2 : sInf S + 2 ≤ d₁ := by omega
    have : a * (sInf S + 2) ≤ a * d₁ := Nat.mul_le_mul_left a hle2
    nlinarith
  have hrem_eq : ((a : ℚ) / b) - 1 / (d₁ : ℚ) = 1 / (d₂ : ℚ) := by
    have hb_ne : (b : ℚ) ≠ 0 := by positivity
    have hd₁_ne : (d₁ : ℚ) ≠ 0 := by positivity
    have hr_q : (a : ℚ) * d₁ - b = r := by
      dsimp [r]
      exact_mod_cast (Nat.cast_sub hlo.le).symm
    have hprod_q : (b : ℚ) * d₁ = (r : ℚ) * d₂ := by exact_mod_cast hd₂_eq
    have hr_ne : (r : ℚ) ≠ 0 := by positivity
    rw [div_sub_div _ _ hb_ne hd₁_ne, mul_one, hr_q, hprod_q]
    field_simp [hr_ne]
  have hd₂_mem : d₂ ∈ ({ n | Odd n } \ {d₁}) := by
    refine ⟨hd₂_odd, ?_⟩
    simp only [mem_singleton_iff]
    omega
  have hstep : ∀ u : ℕ,
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) (u + 1) = 0 := by
    intro u
    conv_lhs => unfold greedyUnitFractionRem
    have hx_not_le : ¬ ((a : ℚ) / b ≤ 0) := by linarith [hx_ioo.1]
    rw [if_neg hx_not_le]
    change greedyUnitFractionRem ({ n | Odd n } \ {sInf S})
      ((a : ℚ) / b - 1 / ((sInf S : ℕ) : ℚ)) u = 0
    rw [hsInf, hrem_eq]
    exact greedy_unit_mem_eq_zero hd₂_pos hd₂_mem u
  have hall : ∀ t ≥ 1, greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) t = 0 := by
    intro t ht
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    exact hstep u
  exact ⟨hx_ioo, hall, eventually_atTop.mpr ⟨1, hall⟩⟩

/-- **Unconditional Infinite Family 1**: Every `a / (2*a*k + a - 1)` with `Even a`, `2 ≤ a`, `1 ≤ k`
terminates in 2 steps (`=ᶠ[atTop] 0`). -/
theorem erdos_282_even_pred_mod {a k : ℕ} (ha_even : Even a) (ha2 : 2 ≤ a) (hk : 1 ≤ k) :
    greedyUnitFractionRem { n | Odd n } ((a : ℚ) / (2 * a * k + a - 1 : ℕ)) =ᶠ[atTop] 0 := by
  let b : ℕ := 2 * a * k + a - 1
  let d₁ : ℕ := 2 * k + 1
  have h2ak : 2 * a ≤ 2 * a * k := Nat.le_mul_of_pos_right (2 * a) (by omega)
  have hb_odd : Odd b := by
    rw [Nat.odd_iff]
    have := Nat.even_iff.mp ha_even
    have : 2 ∣ 2 * a * k := dvd_mul_of_dvd_left (dvd_mul_right 2 a) k
    omega
  have hd₁_odd : Odd d₁ := ⟨k, rfl⟩
  have had : a * d₁ = 2 * a * k + a := by dsimp [d₁]; ring
  have hsub : a * d₁ - b = 1 := by dsimp [b]; rw [had]; omega
  refine (erdos_282_two_step_master (d₁ := d₁) (by omega) (by dsimp [b]; omega)
    hb_odd hd₁_odd (by dsimp [b]; rw [had]; omega) (by dsimp [b]; rw [had]; omega) ?_).2.2
  rw [hsub]
  exact one_dvd _

/-- **Unconditional Infinite Family 2**: `2 / (4*k + 1)` terminates in 2 steps for all `k ≥ 1`. -/
theorem erdos_282_two_div_one_mod_four {k : ℕ} (hk : 1 ≤ k) :
    greedyUnitFractionRem { n | Odd n } ((2 : ℚ) / (4 * k + 1 : ℕ)) =ᶠ[atTop] 0 := by
  simpa [show 2 * 2 * k + 2 - 1 = 4 * k + 1 by omega] using
    erdos_282_even_pred_mod (a := 2) (k := k) ⟨1, rfl⟩ le_rfl hk

/-- **Unconditional Infinite Family 3**: `2 / (12*k + 3)` terminates in 2 steps for all `k ≥ 1`. -/
theorem erdos_282_two_div_three_mod_twelve {k : ℕ} (hk : 1 ≤ k) :
    greedyUnitFractionRem { n | Odd n } ((2 : ℚ) / (12 * k + 3 : ℕ)) =ᶠ[atTop] 0 := by
  let b : ℕ := 12 * k + 3
  let d₁ : ℕ := 6 * k + 3
  have hb_odd : Odd b := by rw [Nat.odd_iff]; omega
  have hd₁_odd : Odd d₁ := by rw [Nat.odd_iff]; omega
  have hsub : 2 * d₁ - b = 3 := by dsimp [b, d₁]; omega
  have hdvd : 3 ∣ b * d₁ := by
    refine dvd_mul_of_dvd_left ⟨4 * k + 1, ?_⟩ d₁
    dsimp [b]; ring
  refine (erdos_282_two_step_master (a := 2) (b := b) (d₁ := d₁)
    (by decide) (by dsimp [b]; omega) hb_odd hd₁_odd
    (by dsimp [b, d₁]; omega) (by dsimp [b, d₁]; omega) ?_).2.2
  rwa [hsub]

/-- **Universal Reduced Step-Parity Law on `ℚ`**:
Subtracting any odd unit fraction `1 / n` from a positive rational `x` with `Odd x.den`
preserves oddness of the reduced denominator and strictly flips numerator parity
whenever the remainder `rem = x - 1 / n` is positive. -/
theorem odd_unit_sub_parity {x : ℚ} {n : ℕ} (hx : 0 < x) (hx_den : Odd x.den)
    (hn : Odd n) (hrem : 0 < x - 1 / (n : ℚ)) :
    Odd (x - 1 / (n : ℚ)).den ∧
      (Odd (x - 1 / (n : ℚ)).num.natAbs ↔ Even x.num.natAbs) := by
  let rem := x - 1 / (n : ℚ)
  let ux : ℕ := x.num.natAbs
  let vx : ℕ := x.den
  let ur : ℕ := rem.num.natAbs
  let vr : ℕ := rem.den
  have hn_pos : 0 < n := by have := Nat.odd_iff.mp hn; omega
  have hvx_pos : 0 < vx := x.den_pos
  have hvr_pos : 0 < vr := rem.den_pos
  have hx_eq : (ux : ℚ) / vx = x := by
    have hnn : 0 ≤ x.num := Rat.num_nonneg.mpr hx.le
    have hcast : (ux : ℤ) = x.num := Int.natAbs_of_nonneg hnn
    have hcast_q : (ux : ℚ) = (x.num : ℚ) := by rw [← Int.cast_natCast, hcast]
    rw [hcast_q]
    exact Rat.num_div_den x
  have hr_eq : (ur : ℚ) / vr = rem := by
    have hnn : 0 ≤ rem.num := Rat.num_nonneg.mpr hrem.le
    have hcast : (ur : ℤ) = rem.num := Int.natAbs_of_nonneg hnn
    have hcast_q : (ur : ℚ) = (rem.num : ℚ) := by rw [← Int.cast_natCast, hcast]
    rw [hcast_q]
    exact Rat.num_div_den rem
  have hq : (ur : ℚ) / vr + 1 / (n : ℚ) = (ux : ℚ) / vx := by
    rw [hr_eq, hx_eq]
    dsimp [rem]
    ring
  have hvx_ne : (vx : ℚ) ≠ 0 := by positivity
  have hvr_ne : (vr : ℚ) ≠ 0 := by positivity
  have hn_ne : (n : ℚ) ≠ 0 := by positivity
  have hvrn_ne : (vr : ℚ) * n ≠ 0 := mul_ne_zero hvr_ne hn_ne
  rw [div_add_div _ _ hvr_ne hn_ne, mul_one, div_eq_div_iff hvrn_ne hvx_ne] at hq
  have hnat : (ur * n + vr) * vx = ux * (vr * n) := by exact_mod_cast hq
  have hvr_odd : Odd vr := by
    by_contra hnot
    have hev : 2 ∣ vr := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)
    have hdvd_rhs : 2 ∣ ux * (vr * n) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hev n) ux
    rw [← hnat, add_mul] at hdvd_rhs
    have hdvd_vr_vx : 2 ∣ vr * vx := dvd_mul_of_dvd_left hev vx
    have hdvd_prod : 2 ∣ ur * (n * vx) := by
      rw [← mul_assoc]
      exact (Nat.dvd_add_iff_left hdvd_vr_vx).mpr hdvd_rhs
    have hnvx_odd : Odd (n * vx) := hn.mul hx_den
    have hcop2 : Nat.Coprime 2 (n * vx) := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro h2
      have := Nat.odd_iff.mp hnvx_odd
      omega
    have hdvd_ur : 2 ∣ ur := hcop2.dvd_of_dvd_mul_right hdvd_prod
    have hcop_r : Nat.Coprime ur vr := rem.reduced
    have hdvd1 : 2 ∣ 1 := by
      rw [← hcop_r.gcd_eq_one]
      exact Nat.dvd_gcd hdvd_ur hev
    omega
  refine ⟨hvr_odd, ?_⟩
  have hmod : ((ur * n + vr) * vx) % 2 = (ux * (vr * n)) % 2 := congrArg (· % 2) hnat
  have ho_n : n % 2 = 1 := Nat.odd_iff.mp hn
  have ho_vx : vx % 2 = 1 := Nat.odd_iff.mp hx_den
  have ho_vr : vr % 2 = 1 := Nat.odd_iff.mp hvr_odd
  have hrhs : (ux * (vr * n)) % 2 = ux % 2 := by
    rw [Nat.mul_mod, Nat.mul_mod vr, ho_vr, ho_n]
    omega
  have hlhs : ((ur * n + vr) * vx) % 2 = (ur + 1) % 2 := by
    rw [Nat.mul_mod, ho_vx, Nat.add_mod, Nat.mul_mod ur, ho_n, ho_vr]
    omega
  rw [hlhs, hrhs] at hmod
  change Odd ur ↔ Even ux
  rw [Nat.odd_iff, Nat.even_iff]
  omega

/-- **Unconditional 1-Step Non-Termination for Even Numerators**:
No `x ∈ (0, 1)` with `Odd x.den` and `Even x.num.natAbs` terminates in 1 step (`t = 0`). -/
theorem even_num_no_one_step {A : Set ℕ} (hA : ∀ n ∈ A, Odd n)
    (hA_inf : ∀ M : ℕ, ∃ n ∈ A, M ≤ n)
    {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den) (hx_even : Even x.num.natAbs) :
    greedyUnitFractionRem A x 0 ≠ 0 := by
  conv_lhs => unfold greedyUnitFractionRem
  have hx_not_le : ¬ (x ≤ 0) := by linarith [hx.1]
  rw [if_neg hx_not_le]
  let S : Set ℕ := { n | n ∈ A ∧ 1 / x ≤ (n : ℚ) }
  have hS_ne : S.Nonempty := by
    obtain ⟨n, hnA, hn_ge⟩ := hA_inf (⌈1 / x⌉₊)
    refine ⟨n, hnA, ?_⟩
    exact (Nat.le_ceil (1 / x)).trans (by exact_mod_cast hn_ge)
  obtain ⟨hnA, _⟩ := Nat.sInf_mem hS_ne
  have hn_odd : Odd (sInf S) := hA _ hnA
  change x - 1 / ((sInf S : ℕ) : ℚ) ≠ 0
  intro hzero
  have hx_eq : x = 1 / ((sInf S : ℕ) : ℚ) := sub_eq_zero.mp hzero
  have hux_pos : 0 ≤ x.num := Rat.num_nonneg.mpr hx.1.le
  have hcast : (x.num.natAbs : ℚ) / x.den = 1 / ((sInf S : ℕ) : ℚ) := by
    have hcast_z : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg hux_pos
    have hcast_q : (x.num.natAbs : ℚ) = (x.num : ℚ) := by rw [← Int.cast_natCast, hcast_z]
    rw [hcast_q, Rat.num_div_den, hx_eq]
  have hn_pos : 0 < sInf S := by have := Nat.odd_iff.mp hn_odd; omega
  rw [div_eq_div_iff (by exact_mod_cast x.den_pos.ne') (by positivity), one_mul] at hcast
  have hnat : x.num.natAbs * sInf S = x.den := by exact_mod_cast hcast
  have ho_den := Nat.odd_iff.mp hx_den
  have he_num := Nat.even_iff.mp hx_even
  have : (x.num.natAbs * sInf S) % 2 = 0 := by
    rw [Nat.mul_mod, he_num]; simp
  omega

/-- **Unconditional 2-Step Non-Termination for Odd Numerators `> 1`**:
No reduced `x ∈ (0, 1)` with `Odd x.den`, `Odd x.num.natAbs`, and `1 < x.num.natAbs`
can terminate at `t = 0` or `t = 1` (every such input requires at least 3 odd unit fractions). -/
theorem odd_num_gt_one_no_two_step {x : ℚ} (hx : x ∈ Set.Ioo 0 1)
    (hx_den : Odd x.den) (hx_odd : Odd x.num.natAbs) (hx_gt : 1 < x.num.natAbs) :
    greedyUnitFractionRem { n | Odd n } x 0 ≠ 0 ∧
      greedyUnitFractionRem { n | Odd n } x 1 ≠ 0 := by
  let S : Set ℕ := { n | Odd n ∧ 1 / x ≤ (n : ℚ) }
  have hS_ne : S.Nonempty := by
    let m := 2 * ⌈1 / x⌉₊ + 1
    refine ⟨m, ⟨⌈1 / x⌉₊, rfl⟩, ?_⟩
    have h1 : 1 / x ≤ (⌈1 / x⌉₊ : ℚ) := Nat.le_ceil (1 / x)
    have h2 : (⌈1 / x⌉₊ : ℚ) ≤ m := by
      dsimp [m]; push_cast; linarith [show (0 : ℚ) ≤ ⌈1 / x⌉₊ by positivity]
    exact h1.trans h2
  obtain ⟨hn_odd, hn_ge⟩ := Nat.sInf_mem hS_ne
  have hd₀_pos : 0 < sInf S := by have := Nat.odd_iff.mp hn_odd; omega
  have hrem_pos : 0 < x - 1 / ((sInf S : ℕ) : ℚ) := by
    have hge : 1 / ((sInf S : ℕ) : ℚ) ≤ x := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact (div_le_iff₀ hx.1).mp hn_ge
    apply lt_of_le_of_ne (sub_nonneg.mpr hge)
    intro hzero
    have hx_eq : x = 1 / ((sInf S : ℕ) : ℚ) := sub_eq_zero.mp hzero.symm
    have hux_nn : 0 ≤ x.num := Rat.num_nonneg.mpr hx.1.le
    have hcast : (x.num.natAbs : ℚ) / x.den = 1 / ((sInf S : ℕ) : ℚ) := by
      have hcast_z : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg hux_nn
      have hcast_q : (x.num.natAbs : ℚ) = (x.num : ℚ) := by rw [← Int.cast_natCast, hcast_z]
      rw [hcast_q, Rat.num_div_den, hx_eq]
    rw [div_eq_div_iff (by exact_mod_cast x.den_pos.ne') (by positivity), one_mul] at hcast
    have hnat : x.num.natAbs * sInf S = x.den := by exact_mod_cast hcast
    have hdvd : x.num.natAbs ∣ x.den := ⟨sInf S, hnat.symm⟩
    have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
    have hdvd1 : x.num.natAbs ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd dvd_rfl hdvd
    have heq1 : x.num.natAbs = 1 := Nat.eq_one_of_dvd_one hdvd1
    omega
  have hstep0 : greedyUnitFractionRem { n | Odd n } x 0 = x - 1 / ((sInf S : ℕ) : ℚ) := by
    conv_lhs => unfold greedyUnitFractionRem
    rw [if_neg (by linarith [hx.1])]
    rfl
  refine ⟨by rw [hstep0]; exact hrem_pos.ne', ?_⟩
  have hstep1 : greedyUnitFractionRem { n | Odd n } x 1 =
      greedyUnitFractionRem ({ n | Odd n } \ {sInf S}) (x - 1 / ((sInf S : ℕ) : ℚ)) 0 := by
    conv_lhs => unfold greedyUnitFractionRem
    rw [if_neg (by linarith [hx.1])]
    rfl
  rw [hstep1]
  obtain ⟨hrem_den, hrem_par⟩ := odd_unit_sub_parity hx.1 hx_den hn_odd hrem_pos
  have hrem_even : Even (x - 1 / ((sInf S : ℕ) : ℚ)).num.natAbs := by
    rw [Nat.even_iff]
    rw [Nat.odd_iff, Nat.even_iff] at hrem_par
    have := Nat.odd_iff.mp hx_odd
    omega
  have hrem_lt1 : x - 1 / ((sInf S : ℕ) : ℚ) < 1 := by
    have : (0 : ℚ) < (1 : ℚ) / ((sInf S : ℕ) : ℚ) := by positivity
    linarith [hx.2]
  apply even_num_no_one_step (fun n hn => hn.1) _ ⟨hrem_pos, hrem_lt1⟩ hrem_den hrem_even
  intro M
  let m := 2 * (M + sInf S) + 1
  refine ⟨m, ⟨⟨M + sInf S, rfl⟩, ?_⟩, by dsimp [m]; omega⟩
  simp only [mem_singleton_iff]
  dsimp [m]
  omega

end
end OddGreedy.GlobalCore

#print axioms OddGreedy.GlobalCore.path_parity_alt
#print axioms OddGreedy.GlobalCore.path_mod4_reflect
#print axioms OddGreedy.GlobalCore.path_mod8_reflect
#print axioms OddGreedy.GlobalCore.no_hits_of_period_not_dvd_four
#print axioms OddGreedy.GlobalCore.no_test_of_period_not_dvd_four
#print axioms OddGreedy.GlobalCore.hits_nearest_wave_alignment
#print axioms OddGreedy.GlobalCore.hits_no_wave_denominator
#print axioms OddGreedy.GlobalCore.test_no_linear_denominator
#print axioms OddGreedy.GlobalCore.no_test_le_2049
#print axioms OddGreedy.GlobalCore.erdos_282_iff_automaton_explicit
#print axioms OddGreedy.GlobalCore.erdos_282_unit_odd
#print axioms OddGreedy.GlobalCore.erdos_282_two_step_master
#print axioms OddGreedy.GlobalCore.erdos_282_even_pred_mod
#print axioms OddGreedy.GlobalCore.erdos_282_two_div_one_mod_four
#print axioms OddGreedy.GlobalCore.erdos_282_two_div_three_mod_twelve
#print axioms OddGreedy.GlobalCore.odd_unit_sub_parity
#print axioms OddGreedy.GlobalCore.even_num_no_one_step
#print axioms OddGreedy.GlobalCore.odd_num_gt_one_no_two_step
