import FormalConjectures.ErdosProblems.«282»

/-!
# Multipliers of odd-greedy returns and transfer of period agreement

A cyclic word of positive numerator and cancellation values has normalized
steps z ↦ z + c z² with c > 0. Every nonzero complex periodic point repels.
-/

namespace OddGreedy.Global

noncomputable section

def step (a : ℝ) (z : ℂ) := z + a * z^2

def slope (a : ℝ) (z : ℂ) := 1 + 2 * (a : ℂ) * z

def run : List ℝ → ℂ → ℂ
  | [], z => z
  | a :: l, z => run l (step a z)

def multiplier : List ℝ → ℂ → ℂ
  | [], _ => 1
  | a :: l, z => multiplier l (step a z) * slope a z

theorem run_deriv (l : List ℝ) (z : ℂ) : HasDerivAt (run l) (multiplier l z) z := by
  induction l generalizing z with
  | nil => exact hasDerivAt_id' z
  | cons a l ih =>
    have hs : HasDerivAt (step a) (slope a z) z := by
      convert
        (hasDerivAt_id' z).add ((hasDerivAt_pow 2 z).const_mul (a : ℂ)) using 1
      all_goals first | rfl | simp [slope, mul_left_comm, mul_comm]
    exact (ih (step a z)).comp z hs

theorem step_im (a : ℝ) (z : ℂ) : (step a z).im = (slope a z).re * z.im := by
  simp [step, slope, pow_two]
  ring

theorem im_bound (l : List ℝ) (z : ℂ) :
    |(run l z).im| ≤ ‖multiplier l z‖ * |z.im| := by
  induction l generalizing z with
  | nil => simp [run, multiplier]
  | cons a l ih =>
    have h := ih (step a z)
    rw [step_im, abs_mul] at h
    rw [run, multiplier, norm_mul, mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _)) (norm_nonneg _))

theorem real_nondecreasing (l : List ℝ) (hl : ∀ a ∈ l, 0 < a)
    (z : ℂ) (hz : z.im = 0) : z.re ≤ (run l z).re := by
  induction l generalizing z with
  | nil => exact le_rfl
  | cons a l ih =>
    have ha := hl a (by simp)
    have h₁ : (step a z).im = 0 := by rw [step_im, hz, mul_zero]
    have h₂ : z.re ≤ (step a z).re := by
      simp [step, pow_two, hz]
      exact mul_nonneg ha.le (mul_self_nonneg z.re)
    exact h₂.trans (ih (fun x hx => hl x (by simp [hx])) _ h₁)

theorem repelling (l : List ℝ) (hne : l ≠ []) (hl : ∀ a ∈ l, 0 < a)
    (z : ℂ) (hz : z ≠ 0) (hfix : run l z = z) : 1 < ‖deriv (run l) z‖ := by
  rw [(run_deriv l z).deriv]
  cases l with
  | nil => contradiction
  | cons a l =>
    have ha := hl a (by simp)
    rw [run] at hfix
    have him : z.im ≠ 0 := by
      intro he
      have hr : z.re ≠ 0 := by
        intro h
        exact hz (Complex.ext h he)
      have h₁ : (step a z).im = 0 := by rw [step_im, he, mul_zero]
      have h₂ : z.re < (step a z).re := by
        simp [step, pow_two, he]
        exact mul_pos ha (mul_self_pos.mpr hr)
      have h₃ := real_nondecreasing l (fun x hx => hl x (by simp [hx])) _ h₁
      rw [hfix] at h₃
      exact h₂.not_ge h₃
    have hs : (slope a z).im ≠ 0 := by simp [slope, ha.ne', him]
    have h := im_bound l (step a z)
    rw [hfix, step_im, abs_mul] at h
    have hp := abs_pos.mpr him
    have hm : 0 < ‖multiplier l (step a z)‖ := by
      by_contra! h'
      have he := le_antisymm h' (norm_nonneg _)
      rw [he, zero_mul] at h
      exact hp.not_ge h
    rw [multiplier, norm_mul]
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [one_mul, mul_assoc]
    exact h.trans_lt (mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_right (Complex.abs_re_lt_norm.mpr hs) hp) hm)

end

#print axioms repelling

end OddGreedy.Global

namespace OddGreedy.Global

/-- A high comparison loses exactly E digits per forward step until threshold. -/
theorem advance {v : ℕ → ℕ → ℕ} {M E : ℕ}
    (loss : ∀ n d, 0 < d → M ≤ v n d → v (n+1) d + E = v n d)
    {i d t : ℕ} (hd : 0 < d) (hit : i ≤ t) (hv : M + E*(t-i) ≤ v i d) :
    v t d + E*(t-i) = v i d := by
  induction t, hit using Nat.le_induction with
  | base => simp
  | succ t hit ih =>
    have he : E*(t+1-i) = E*(t-i) + E := by
      rw [show t+1-i = (t-i)+1 by omega, Nat.mul_add, Nat.mul_one]
    rw [he] at hv ⊢
    have h := ih (by omega)
    have h' := loss t d hd (by omega)
    omega

/-- If the old shift has just reached its last high comparison,
a different shift cannot transfer it to an earlier, closer pair. -/
theorem transfer {x : ℕ → ℕ} {p M E : ℕ} {v : ℕ → ℕ → ℕ}
    (he : 0 < E)
    (congr : ∀ n d a, 0 < d → (a ≤ v n d ↔ x n ≡ x (n+d) [MOD p^a]))
    (loss : ∀ n d, 0 < d → M ≤ v n d → v (n+1) d + E = v n d)
    {i d t k r : ℕ} (hd : 0 < d) (hr : 0 < r)
    (hold : M + E*(t-i) ≤ v i d) (hlast : v t d < M + E)
    (hkr : k+r ≤ t) (hir : i+r ≤ t) :
    v k r < M + E + E*(t-r+d-k) := by
  by_contra! hc
  have hsplit : E*(t-i) = E*(t-r-i) + E*r := by
    rw [← Nat.mul_add, show t-r-i+r = t-i by omega]
  have ht := advance loss hd (show i ≤ t by omega) hold
  have ht' := advance loss hd (show i ≤ t-r by omega) (by omega)
  have hrpos := Nat.mul_pos he hr
  have h₁ : x (t-r) ≡ x t [MOD p^(v t d + 1)] := by
    have hb : E*(t-r-k) ≤ E*(t-r+d-k) := Nat.mul_le_mul_left E (by omega)
    have h := advance loss hr (show k ≤ t-r by omega) (by omega)
    have hx := (congr (t-r) r (v t d + 1) hr).mp (by omega)
    rwa [show t-r+r=t by omega] at hx
  have h₂ : x (t-r+d) ≡ x (t+d) [MOD p^(v t d + 1)] := by
    have h := advance loss hr (show k ≤ t-r+d by omega) (by omega)
    have hx := (congr (t-r+d) r (v t d + 1) hr).mp (by omega)
    rwa [show t-r+d+r=t+d by omega] at hx
  have h₃ := (congr (t-r) d (v t d + 1) hd).mp (by omega)
  have h := (congr t d (v t d + 1) hd).mpr (h₁.symm.trans (h₃.trans h₂))
  omega

#print axioms transfer

end OddGreedy.Global

namespace OddGreedy.Global

/-- First entry and uniqueness at high valuation.
At a fixed prime and lag, D counts the valuation of the differences,
J that of the reflected secants, and U bounds any simultaneous divisibility. -/
theorem high_jump {D J : ℕ → ℕ} {U i e : ℕ}
    (jump : ∀ m, D (m+1) = D m + J m)
    (bound : ∀ m, min (D m) (J m) ≤ U)
    (he : U < e) (h : e ≤ J i) :
    (∀ m, m ≤ i → D m < e) ∧ (∀ m, i < m → e ≤ D m) ∧
      (∀ m, U < J m → m = i) := by
  have mono : Monotone D := monotone_nat_of_le_succ (fun n => by rw [jump n]; omega)
  have h₀ := bound i
  have h₁ := jump i
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
  · have := mono hm
    omega
  · have := mono (show i+1 ≤ m by omega)
    omega
  · have h₂ := bound m
    rcases lt_trichotomy m i with hmi | hmi | hmi
    · have h₃ := mono (show m+1 ≤ i by omega)
      have h₄ := jump m
      omega
    · exact hmi
    · have h₃ := mono (show i+1 ≤ m by omega)
      omega

#print axioms high_jump

end OddGreedy.Global

namespace OddGreedy.Global

open Finset

/-- Among N+1 successive reductions of precision on N+1 inputs, at least
one does not merge any residue classes. -/
theorem stationary_digits (x : ℕ → ℕ) (p c e N : ℕ) :
    ∃ a, e - N*c ≤ a ∧ a ≤ e ∧ ∀ i ≤ N, ∀ j ≤ N,
      x i ≡ x j [MOD p^(a-c)] → x i ≡ x j [MOD p^a] := by
  let R := fun a : ℕ => (range (N+1)).image (fun i => x i % p^a)
  have step (a : ℕ) (b : ℕ) (hle : b ≤ a) :
      (R a).image (fun z => z % p^b) = R b := by
    unfold R
    rw [image_image]
    exact congrArg (fun f : ℕ → ℕ => (range (N+1)).image f)
      (funext (fun i => Nat.mod_mod_of_dvd (x i) (pow_dvd_pow p hle)))
  obtain ⟨k,hk,hcard⟩ : ∃ k ≤ N, (R (e - k*c - c)).card = (R (e-k*c)).card := by
    by_contra! hn
    have bound (k : ℕ) (hk : k ≤ N+1) : (R (e-k*c)).card + k ≤ N+1 := by
      induction k with
      | zero =>
        simpa [R] using (card_image_le (s := range (N+1)) (f := fun i => x i % p^e))
      | succ k ih =>
        have hh := ih (by omega)
        have hd := hn k (by omega)
        have hle : (R (e-k*c-c)).card ≤ (R (e-k*c)).card := by
          rw [← step (e-k*c) (e-k*c-c) (by omega)]
          exact card_image_le
        rw [Nat.succ_mul, ← Nat.sub_sub]
        omega
    have hi := bound (N+1) le_rfl
    have hpos : 0 < (R (e-(N+1)*c)).card := by
      apply card_pos.mpr
      exact (nonempty_range_iff.mpr (by omega)).image _
    omega
  refine ⟨e-k*c, Nat.sub_le_sub_left (Nat.mul_le_mul_right c hk) e,
    Nat.sub_le _ _, ?_⟩
  intro i hi j hj he
  rw [← step (e-k*c) (e-k*c-c) (by omega)] at hcard
  have inj := card_image_iff.mp hcard
  have hm (l : ℕ) (hl : l ≤ N) : x l % p^(e-k*c) ∈ R (e-k*c) :=
    mem_image_of_mem _ (mem_range.mpr (by omega))
  apply inj (hm i hi) (hm j hj)
  simp only [Nat.mod_mod_of_dvd _ (pow_dvd_pow p (Nat.sub_le (e-k*c) c))]
  exact he

/-- For the true residue classes at a precision at most N*c below
the requested precision, every congruence propagates to the next pair. -/
theorem closure_precision {x : ℕ → ℕ} {p c : ℕ}
    (loss : ∀ i j a, x i ≡ x j [MOD p^a] → x (i+1) ≡ x (j+1) [MOD p^(a-c)])
    (e N : ℕ) :
    ∃ a, e-N*c ≤ a ∧ a ≤ e ∧ ∀ i < N, ∀ j < N,
      x i ≡ x j [MOD p^a] → x (i+1) ≡ x (j+1) [MOD p^a] := by
  obtain ⟨a, hlo, hhi, h⟩ := stationary_digits x p c e N
  exact ⟨a, hlo, hhi, fun i hi j hj hq =>
    h (i+1) hi (j+1) hj (loss i j a hq)⟩

#print axioms closure_precision

end OddGreedy.Global
