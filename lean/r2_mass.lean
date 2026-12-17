import FormalConjectures.ErdosProblems.«282»

/-!
# Accumulating the prime mass and excluding a gap

These finite real inequalities are used on the logarithms of primes
dividing a single denominator. They do not assume a polynomial height
inequality or any conjecture about greedy fractions.
-/

namespace OddGreedy.Mass

open Finset

/-- Nonnegative numbers sorted with successive ratio at least β.
The last number is indexed by n. -/
theorem accumulated (x : ℕ → ℝ) (n : ℕ) (β : ℝ) (hz : 0 ≤ x 0)
    (hx : ∀ i < n, β * x i ≤ x (i+1)) :
    (β-1) * (∑ i ∈ range (n+1), x i) ≤ β * x n := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have h := ih (fun i hi => hx i (by omega))
    rw [sum_range_succ]
    linarith [hx n (by omega)]

/-- An intervening prime between the last prime and a proposed successor
requires the successor to cover β(β−1) times *all* the earlier mass. -/
theorem intervening (x : ℕ → ℝ) (n : ℕ) {β r y : ℝ} (hβ : 0 ≤ β)
    (hz : 0 ≤ x 0) (hx : ∀ i < n, β * x i ≤ x (i+1))
    (hr : β * x n ≤ r) (hy : β * r ≤ y) :
    β * (β-1) * (∑ i ∈ range (n+1), x i) ≤ y := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((accumulated x n β hz hx).trans hr) hβ).trans hy

/-- A count-free exclusion, valid when β(β−1) is above one and the
successor has approximately the previous sum as its logarithm. -/
theorem no_gap (x : ℕ → ℝ) (n : ℕ) {β y : ℝ} (hβ : 0 ≤ β)
    (hz : 0 ≤ x 0) (hx : ∀ i < n, β * x i ≤ x (i+1))
    (hs : y < β * (β-1) * (∑ i ∈ range (n+1), x i)) :
    ¬ ∃ r : ℝ, β * x n ≤ r ∧ β * r ≤ y := by
  rintro ⟨r, hr, hy⟩
  exact (not_le_of_gt hs) (intervening x n hβ hz hx hr hy)

/-- The same exclusion with no geometric-sum hypothesis on the inputs.
Here β = 2/α−1. The hypothesis on α is valid for 0 < α < 3−√5. -/
theorem threshold {α : ℝ} (hα : 0 < α) (h : α < 3 - Real.sqrt 5) :
    1 < (2/α - 1) * ((2/α - 1) - 1) := by
  have he : (2/α - 1) * ((2/α - 1) - 1) - 1 =
      (α^2 - 6*α + 4) / α^2 := by field_simp; ring
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hl : 0 < 3 - α - Real.sqrt 5 := by linarith
  have hr : 0 < 3 - α + Real.sqrt 5 := by linarith [Real.sqrt_nonneg 5]
  have hpos : 0 < α^2 - 6*α + 4 := by nlinarith [mul_pos hl hr]
  exact sub_pos.mp (he.symm ▸ div_pos hpos (sq_pos_of_pos hα) :
    0 < (2/α - 1) * ((2/α - 1) - 1) - 1)

end OddGreedy.Mass

#print axioms OddGreedy.Mass.accumulated
#print axioms OddGreedy.Mass.intervening
#print axioms OddGreedy.Mass.no_gap
#print axioms OddGreedy.Mass.threshold

namespace OddGreedy.Mass

/-- Cost contraction in the two possible cases of the first composite
choice of a high stretch. Here A and B are a_{j−1} and a_j. -/
theorem cofactor_contraction {u A B c H η p r : ℝ}
    (hH : 0 < H) (hr : 0 < r) (hη : 0 < η)
    (ha : A ≤ c*H) (hb : η*H < B)
    (hs : u*r*B < p^2*A)
    (hu : 5 ≤ u ∨ (u = 3 ∧ 3*η*H < 2*B)) :
    9*η*r < 2*c*p^2 := by
  have h0 := mul_pos hη hH
  have hl : 9*η*H < 2*u*B := by
    rcases hu with h | ⟨h, h'⟩
    · nlinarith [mul_le_mul_of_nonneg_right h (le_trans h0.le hb.le)]
    · rw [h]; linarith
  apply (mul_lt_mul_iff_left₀ hH).mp
  linarith [mul_lt_mul_of_pos_right hl hr, mul_le_mul_of_nonneg_left ha (sq_nonneg p)]

/-- Finite collection descent. W m c expresses the existence of m+1
well-separated pairs under a common normalized height bound c. -/
theorem finite_descent {W : ℕ → ℝ → Prop} {ρ l : ℝ}
    (hρ : ρ < 1) (hl : 0 < l)
    (initial : ∀ m, W m 1)
    (cost : ∀ m c, W m c → l ≤ c)
    (improve : ∀ m c, W (m+1) c → W m (ρ*c)) : False := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hl hρ
  have iter (j m : ℕ) : W m (ρ^j) := by
    induction j generalizing m with
    | zero => simpa using initial m
    | succ j ih =>
      rw [pow_succ']
      exact improve m _ (ih (m+1))
  exact (not_le_of_gt hn) (cost 0 _ (iter n 0))

end OddGreedy.Mass

#print axioms OddGreedy.Mass.cofactor_contraction
#print axioms OddGreedy.Mass.finite_descent
