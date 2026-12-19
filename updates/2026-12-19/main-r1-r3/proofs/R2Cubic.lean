import FormalConjectures.ErdosProblems.«282»

/-!
# Exact threshold in the four-step recurrence for remaining masses

This file starts after the forced-prefix calculation. It proves the
unbounded-growth contradiction, including rigidity at equality, from
the inequalities on the successive normalized blocks.
-/

namespace OddGreedy.Cubic

noncomputable section

def cap (r : ℝ) : ℝ := 2 / r^2
def threshold (r : ℝ) : ℝ := 16*(1-cap r)

structure Blocks (r : ℝ) (R z u : ℕ → ℝ) : Prop where
  pos : 0 < r
  initial : threshold r ≤ R 0
  bounded : ∃ B, ∀ j, R j ≤ B
  head : ∀ j, z j ≤ cap r
  used : ∀ j, r*u j ≤ z j
  remainder : ∀ j, 16 * (R j - u j + 1 - z j) ≤ R (j+1)

variable {r B d : ℝ} {R z u : ℕ → ℝ}

theorem cubic_sign (hr : 0 < r) :
    r^3 * (threshold r - cap r/r) = 2*(8*r^3 - 16*r - 1) := by
  unfold threshold cap
  field_simp
  ring

theorem finite_growth (h : Blocks r R z u) (hs : 0 ≤ 8*r^3 - 16*r - 1) :
    ∀ j n : ℕ, threshold r ≤ R j ∧
      R j + (n:ℝ) * (R j - threshold r + (threshold r - cap r/r)) ≤ R (j+n) := by
  have hp := h.pos
  have hb : 0 ≤ threshold r - cap r/r := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < r^3 by positivity)
    rw [cubic_sign hp]
    linarith
  have step (k : ℕ) : threshold r +
      16*(R k - threshold r + (threshold r - cap r/r)) ≤ R (k+1) := by
    have hu : u k ≤ cap r/r := by
      rw [le_div_iff₀ hp, mul_comm]
      exact (h.used k).trans (h.head k)
    have h1 := h.remainder k
    have h2 := h.head k
    unfold threshold
    linarith
  have hlo (k : ℕ) : threshold r ≤ R k := by
    induction k with
    | zero => exact h.initial
    | succ k ih => linarith [step k]
  intro j n
  refine ⟨hlo j, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← Nat.add_assoc]
    have h0 : 0 ≤ (n:ℝ) * (R j - threshold r + (threshold r - cap r/r)) :=
      mul_nonneg (by positivity) (by linarith [hlo j])
    linarith [hlo j, step (j+n)]

theorem rigidity (h : Blocks r R z u) (hs : 0 ≤ 8*r^3 - 16*r - 1) :
    8*r^3 - 16*r - 1 = 0 ∧
    ∀ j, R j = threshold r ∧ z j = cap r ∧ u j = threshold r := by
  obtain ⟨B,hB⟩ := h.bounded
  have hp := h.pos
  have hb : 0 ≤ threshold r - cap r/r := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < r^3 by positivity)
    rw [cubic_sign hp]
    linarith
  have eq (j : ℕ) : R j = threshold r ∧ threshold r = cap r/r := by
    have h1 := (finite_growth h hs j 0).1
    suffices h2 : R j - threshold r + (threshold r - cap r/r) ≤ 0 by
      constructor <;> linarith
    by_contra! h2
    obtain ⟨n, hn⟩ := exists_nat_gt ((B-R j) /
        (R j - threshold r + (threshold r - cap r/r)))
    rw [div_lt_iff₀ h2] at hn
    linarith [(finite_growth h hs j n).2, hB (j+n)]
  have hh := (eq 0).2
  constructor
  · have hh' := cubic_sign hp
    rw [← hh, sub_self, mul_zero] at hh'
    linarith
  intro j
  have hl : u j ≤ threshold r := by
    rw [hh, le_div_iff₀ hp, mul_comm]
    exact (h.used j).trans (h.head j)
  refine ⟨(eq j).1, ?_⟩
  have hh' : threshold r = 16*(1-cap r) := rfl
  constructor <;> linarith [h.remainder j, h.head j, (eq j).1, (eq (j+1)).1]

theorem no_blocks (h : Blocks r R z u) (hs : 0 < 8*r^3 - 16*r - 1) : False :=
  hs.ne' (rigidity h hs.le).1

end

end OddGreedy.Cubic

#print axioms OddGreedy.Cubic.finite_growth
#print axioms OddGreedy.Cubic.rigidity
#print axioms OddGreedy.Cubic.no_blocks

