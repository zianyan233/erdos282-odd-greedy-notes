import Mathlib

/-!
# A real-power test for an infinite odd-greedy word

The numerator sequence can be unreduced. The tests on a positive real
parameter involve independent integer witnesses at each index.
-/

namespace OddGreedy.PowerTest
open Set
noncomputable section

/-- The symbols are positive and every raw gap is strictly below two. -/
structure Word (a : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < a i
  gap : ∀ i, a (i+1) < 2 * a i

def cap (a : ℕ → ℕ) (i : ℕ) : ℕ := 2^i * a 0

/-- These factors depend only on the word. -/
def scale (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => 2 * a i * scale a i ^ 2

/-- A pure power at a prescribed scale. -/
def wave (a : ℕ → ℕ) (i : ℕ) (t : ℝ) : ℝ :=
  t ^ (2^i) / scale a i

/-- Equivalently (2b + c)^2 + (2ad - c^2). -/
def square (a : ℕ → ℕ) (i b : ℕ) : ℝ :=
  4*(b : ℝ)*(b + (a (i+1) : ℝ)) + 2*(a i : ℝ)*a (i+2)

def admissible (a : ℕ → ℕ) (i b : ℕ) : Prop :=
  128 * cap a i ^ 3 ≤ b ∧ Odd b ∧ a i ∣ b + a (i+1)

/-- Every witness b here is local to one test only. -/
def Hits (a : ℕ → ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ i, ∃ b, admissible a i b ∧ |wave a i t ^ 2 - square a i b| ≤ 1

/-- The exact recurrence on a fixed word. -/
structure Chain (a b : ℕ → ℕ) : Prop where
  adm : ∀ i, admissible a i (b i)
  law : ∀ i, a i * b (i+1) = b i * (b i + a (i+1))

variable {a b : ℕ → ℕ}

lemma cap_succ (a : ℕ → ℕ) (i : ℕ) : cap a (i+1) = 2 * cap a i := by
  simp only [cap, pow_succ]
  ring

lemma Word.bound (h : Word a) (i : ℕ) : a i ≤ cap a i := by
  induction i with
  | zero => simp [cap]
  | succ i ih =>
    rw [cap_succ]
    exact (h.gap i).le.trans (Nat.mul_le_mul_left _ ih)

lemma Word.scale_pos (h : Word a) (i : ℕ) : 0 < scale a i := by
  induction i with
  | zero => simp [scale]
  | succ i ih =>
    rw [scale]
    have := h.pos i
    positivity

@[simp] lemma wave_zero (a : ℕ → ℕ) (t : ℝ) : wave a 0 t = t := by
  simp [wave, scale]

lemma Word.squaring (h : Word a) (i : ℕ) (t : ℝ) :
    wave a i t ^ 2 = 2 * (a i : ℝ) * wave a (i+1) t := by
  have ha : (a i : ℝ) ≠ 0 := by exact_mod_cast (h.pos i).ne'
  have hs : (scale a i : ℝ) ≠ 0 := by exact_mod_cast (h.scale_pos i).ne'
  unfold wave
  rw [scale, pow_succ (2 : ℕ) i, pow_mul]
  push_cast
  field_simp

lemma Word.onto (h : Word a) (i : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∃ t : ℝ, 0 ≤ t ∧ wave a i t = y := by
  induction i generalizing y with
  | zero => exact ⟨y,hy,wave_zero a y⟩
  | succ i ih =>
    have ha : (0:ℝ) < a i := by exact_mod_cast h.pos i
    obtain ⟨t,ht,he⟩ := ih (Real.sqrt_nonneg (2 * (a i : ℝ) * y))
    refine ⟨t,ht,mul_left_cancel₀ (show (2:ℝ) * a i ≠ 0 by positivity) ?_⟩
    rw [← h.squaring,he,Real.sq_sqrt (by positivity)]

/-- A square hit controls the center at the preceding coefficient's scale. -/
lemma center_bound {L A C D B Z T : ℝ}
    (hL : 1 ≤ L) (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : A ≤ L) (hc : C ≤ 2*L) (hd : D ≤ 4*L)
    (hb : 128 * L^3 ≤ B) (hz : 0 ≤ Z) (hz' : Z ≤ L) (ht : 0 ≤ T)
    (he : |T^2 - (4*B*(B+C) + 2*A*D)| ≤ 1) :
    |2*Z*T - 2*Z*(2*B+C)| ≤ 1 := by
  have hL' : 0 < L := by linarith
  have hL2 : 1 ≤ L^2 := by nlinarith
  have hAD : A*D ≤ L*(4*L) := by gcongr
  have hC2 : C^2 ≤ (2*L)^2 := by gcongr
  have hdiff : |T^2 - (2*B+C)^2| ≤ 9*L^2 := by
    rw [abs_le] at he ⊢
    constructor <;> nlinarith [mul_nonneg hA hD, sq_nonneg C]
  have hB : 0 < B := by exact lt_of_lt_of_le (by positivity) hb
  have hsum : 0 < T + (2*B+C) := by positivity
  apply le_of_mul_le_mul_right _ hsum
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Z),mul_assoc,
    ← abs_of_pos hsum,← abs_mul,mul_comm (T - (2*B+C)),← sq_sub_sq]
  calc
    _ ≤ (2*L) * (9*L^2) := by gcongr
    _ ≤ 1 * |T + (2*B+C)| := by
      rw [abs_of_pos hsum]
      nlinarith [show 0 ≤ L^3 by positivity]

lemma Word.center (h : Word a) {t : ℝ} (ht : 0 ≤ t) (i B Z : ℕ)
    (hz : Z ≤ cap a i) (hb : 128 * cap a i ^ 3 ≤ B)
    (he : |wave a i t ^ 2 - square a i B| ≤ 1) :
    |2 * (Z : ℝ) * wave a i t - 2 * (Z : ℝ) * (2 * B + (a (i+1) : ℝ))| ≤ 1 := by
  have hab := h.bound i
  have hcb := h.bound (i+1)
  have hdb := h.bound (i+2)
  rw [cap_succ] at hcb
  rw [cap_succ a (i+1),cap_succ,show 2 * (2 * cap a i) = 4 * cap a i by ring] at hdb
  apply center_bound (L := cap a i) (A := a i) (D := a (i+2))
  · exact_mod_cast (h.pos i).trans_le hab
  · positivity
  · positivity
  · positivity
  · exact_mod_cast hab
  · exact_mod_cast hcb
  · exact_mod_cast hdb
  · exact_mod_cast hb
  · positivity
  · exact_mod_cast hz
  · unfold wave
    positivity
  · exact he

lemma Word.precision (h : Word a) {t : ℝ} (ht : 0 ≤ t) (i B : ℕ)
    (hb : 128 * cap a (i+1) ^ 3 ≤ B)
    (he : |wave a (i+1) t ^ 2 - square a (i+1) B| ≤ 1) :
    |wave a i t ^ 2 - 2 * (a i : ℝ) * (2 * B + (a (i+2) : ℝ))| ≤ 1 := by
  rw [h.squaring]
  have := h.bound i
  exact h.center ht (i+1) B (a i) (by rw [cap_succ]; omega) hb he

lemma square_eq (hc : Chain a b) (i : ℕ) :
    square a i (b i) =
      2 * (a i : ℝ) * (2 * b (i+1) + (a (i+2) : ℝ)) := by
  have h : (a i : ℝ) * b (i+1) = (b i : ℝ) * (b i + (a (i+1) : ℝ)) := by
    exact_mod_cast hc.law i
  unfold square
  linear_combination -4 * h

/-- An infinite chain supplies one real parameter by nested compact sets. -/
theorem Chain.hits (hc : Chain a b) (h : Word a) : ∃ t : ℝ, Hits a t := by
  let s (i : ℕ) := {t : ℝ | 0 ≤ t ∧ |wave a i t ^ 2 - square a i (b i)| ≤ 1}
  have closed (i : ℕ) : IsClosed (s i) := by
    have hh : Continuous (fun t => |wave a i t ^ 2 - square a i (b i)|) := by
      unfold wave
      fun_prop
    exact isClosed_Ici.inter (isClosed_le hh continuous_const)
  have ne (i : ℕ) : (s i).Nonempty := by
    obtain ⟨t,ht,he⟩ := h.onto i (Real.sqrt_nonneg (square a i (b i)))
    refine ⟨t,ht,?_⟩
    rw [he,Real.sq_sqrt (by unfold square; positivity),sub_self,abs_zero]
    norm_num
  have nest (i : ℕ) : s (i+1) ⊆ s i := by
    intro t ht
    refine ⟨ht.1,?_⟩
    rw [square_eq hc i]
    exact h.precision ht.1 i _ (hc.adm _).1 ht.2
  have comp : IsCompact (s 0) := by
    refine (isCompact_Icc (a := (0:ℝ)) (b := square a 0 (b 0) + 2)).of_isClosed_subset
      (closed 0) ?_
    intro t ht
    refine ⟨ht.1,?_⟩
    have e := (abs_le.mp ht.2).2
    rw [wave_zero] at e
    nlinarith [sq_nonneg (t-1)]
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      s nest ne comp closed
  have hm : ∀ i, t ∈ s i := mem_iInter.mp ht
  exact ⟨t,(hm 0).1,fun i => ⟨b i,hc.adm i,(hm i).2⟩⟩

/-- Integer separation recovers the exact recurrence from independent hits. -/
theorem Hits.realized (h : Word a) {t : ℝ} (ht : Hits a t) :
    ∃ b, Chain a b ∧ ∀ i, |wave a i t ^ 2 - square a i (b i)| ≤ 1 := by
  choose b had he using ht.2
  refine ⟨b,⟨had,fun i => ?_⟩,he⟩
  have h₁ := abs_le.mp (he i)
  have h₂ := abs_le.mp (h.precision ht.1 i _ (had (i+1)).1 (he (i+1)))
  unfold square at h₁
  have hl : 4 * (a i : ℝ) * b (i+1) ≤ 4 * (b i : ℝ) * (b i + (a (i+1) : ℝ)) + 2 :=
    by linarith
  have hr : 4 * (b i : ℝ) * (b i + (a (i+1) : ℝ)) ≤ 4 * (a i : ℝ) * b (i+1) + 2 :=
    by linarith
  norm_cast at hl hr
  simp only [mul_assoc] at hl hr
  omega

theorem Hits.chain (h : Word a) {t : ℝ} (ht : Hits a t) : ∃ b, Chain a b := by
  obtain ⟨b,hc,_⟩ := ht.realized h
  exact ⟨b,hc⟩

theorem hits_iff (h : Word a) : (∃ t, Hits a t) ↔ ∃ b, Chain a b :=
  ⟨fun ⟨_,ht⟩ => Hits.chain h ht, fun ⟨_,hc⟩ => hc.hits h⟩

/-- Rational values with a small denominator would force an exact center. -/
lemma force_center (h : Word a) {t : ℝ} (ht : 0 ≤ t) (i B q p : ℕ)
    (hq : 0 < q) (hs : q ≤ cap a i) (hb : 128 * cap a i ^ 3 ≤ B)
    (he : |wave a i t ^ 2 - square a i B| ≤ 1)
    (hp : (q : ℝ) * wave a i t = p) :
    wave a i t = 2 * B + (a (i+1) : ℝ) := by
  have hh := h.center ht i B q hs hb he
  rw [mul_assoc, hp] at hh
  have ⟨hl,hr⟩ := abs_le.mp hh
  have h₁ : 2 * (p : ℝ) ≤ 2 * q * (2 * B + (a (i+1) : ℝ)) + 1 := by linarith
  have h₂ : 2 * (q : ℝ) * (2 * B + (a (i+1) : ℝ)) ≤ 2 * p + 1 := by linarith
  norm_cast at h₁ h₂
  rw [mul_assoc] at h₁ h₂
  apply mul_left_cancel₀ (show (q : ℝ) ≠ 0 by positivity)
  rw [hp]
  exact_mod_cast (show p = q * (2 * B + a (i+1)) by omega)

/-- One integral scaled power forces an even next symbol and
another integral scaled power. -/
lemma center_next (h : Word a) {t : ℝ} (ht : 0 ≤ t) (hc : Chain a b)
    (he : ∀ i, |wave a i t ^ 2 - square a i (b i)| ≤ 1) (i : ℕ)
    (hp : wave a i t = 2 * b i + (a (i+1) : ℝ)) :
    2 ∣ a (i+1) ∧ wave a (i+1) t = 2 * b (i+1) + (a (i+2) : ℝ) := by
  have ha := h.pos i
  have hn : wave a (i+1) t = 2 * b (i+1) + (a (i+2) : ℝ) := by
    apply force_center h ht (i+1) (b (i+1)) (2*a i) ((2*b i+a (i+1))^2)
      (by omega) (by rw [cap_succ]; exact Nat.mul_le_mul_left _ (h.bound _))
      (hc.adm _).1 (he _)
    push_cast
    rw [← h.squaring,hp]
  have hh := h.squaring i t
  rw [hp,hn,← square_eq hc] at hh
  unfold square at hh
  have hk : (a (i+1) : ℝ)^2 = 2 * (a i : ℝ) * a (i+2) := by linarith
  norm_cast at hk
  refine ⟨Nat.prime_two.dvd_of_dvd_pow (n := 2) ?_,hn⟩
  rw [hk,mul_assoc]
  exact dvd_mul_right _ _

/-- At every index, the scaled power avoids every rational of denominator
at most the corresponding cap. -/
theorem Hits.no_small_denominator (h : Word a) {t : ℝ} (ht : Hits a t)
    (i q p : ℕ) (hq : 0 < q) (hs : q ≤ cap a i) :
    (q : ℝ) * wave a i t ≠ p := by
  intro hp
  obtain ⟨b,hc,he⟩ := ht.realized h
  have hh := force_center h ht.1 i _ q p hq hs (hc.adm _).1 (he _) hp
  have ⟨hd,hn⟩ := center_next h ht.1 hc he i hh
  have hd' := (center_next h ht.1 hc he (i+1) hn).1
  have hb := hd.trans (hc.adm (i+1)).2.2
  have ho := Nat.odd_iff.mp (hc.adm (i+1)).2.1
  omega

end
end OddGreedy.PowerTest

#print axioms OddGreedy.PowerTest.hits_iff

#print axioms OddGreedy.PowerTest.Hits.no_small_denominator
