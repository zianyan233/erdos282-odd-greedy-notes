import BranchCount
import Norm
import CriticalValues

/-!
# Every passing parameter is transcendental

An algebraic parameter would give bounded bidegree at every shift.
For one fixed input curve, take a block long enough that the number
of distinct critical values exceeds the input and output exceptions.
-/

namespace OddGreedy.PowerTest.Moving
open Polynomial Polynomial.Bivariate Curves Mahler
noncomputable section
set_option maxHeartbeats 1200000

variable {a b : ℕ → ℕ} {t : ℝ}

variable {f g : ℕ → ℝ*}

lemma Frame.block_eval (h : Frame a f g) (m : ℕ) :
    aeval (f 0) (block (letter a h.word) m) = f m := by
  induction m with
  | zero => exact aeval_X _
  | succ m ih =>
    rw [value,ih,quad]
    exact (div_eq_iff (letter_nonzero h.word m)).mpr ((mul_comm _ _).trans (h.step m)).symm

lemma Frame.wave_eval (h : Frame a f g) (m : ℕ) :
    ∃ c : F, c ≠ 0 ∧ aeval (g 0) (C c * X^(2^m)) = g m := by
  obtain ⟨c,hc,he⟩ := (h.scaled 0 m).2
  refine ⟨c⁻¹,inv_ne_zero hc,?_⟩
  rw [map_mul,aeval_C,map_pow,aeval_X,he,Nat.zero_add,map_inv₀,
    inv_mul_cancel_left₀ ((_root_.map_ne_zero _).mpr hc)]

lemma Frame.incompatible (h : Frame a f g) (hb : Chain a b) {N : ℕ}
    (hN : ∀ s, ∃ c : Box N → F, (∃ j, c j ≠ 0) ∧
      ∑ j, algebraMap F ℝ* (c j) * (g s ^ j.1.val * f s ^ j.2.val) = 0) : False := by
  have curves (s : ℕ) : ∃ A : (↥F)[X][Y], Irreducible A ∧
      aevalAeval (f s) (g s) A = 0 ∧ (swap A).natDegree ≤ N ∧ A.natDegree ≤ N := by
    obtain ⟨c,hc,hv⟩ := hN s
    exact Curves.extract hc hv
  obtain ⟨A,hA,hA₀,_⟩ := curves 0
  let m := (exceptional A).natDegree + (N+N)*N + 1
  obtain ⟨D,hD,hD₀,h₁,h₂⟩ := curves (2*m)
  obtain ⟨S,hs,hh⟩ := many h.word hb m
  obtain ⟨c,hc,he⟩ := h.wave_eval (2*m)
  have ht (i) := faster (h.big i)
  have hu := Curves.count _ _ (ht 0) (h.Z_far 0) hA hA₀ hD h₁ h₂
    (block (letter a h.word) (2*m)) (2^(2*m)) (by positivity) c hc
    (by rw [h.block_eval]; exact ht _) (by rw [h.block_eval,he]; exact hD₀) S hh
  rw [hs] at hu
  exact Nat.not_succ_le_self _ hu

lemma Data.impossible (h : Data a b t) {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℝ) (z : K) (hz : σ z = t) : False := by
  obtain ⟨N,hN⟩ := h.vanish σ z hz
  exact h.frame.incompatible h.chain hN

end
end OddGreedy.PowerTest.Moving

namespace OddGreedy.PowerTest

variable {a : ℕ → ℕ} {t : ℝ}

/-- The explicitly decoded denominator sequence is itself a chain. -/
theorem test_data (ha : Word a) (ht : Test a t) : Moving.Data a (witness a t) t := by
  obtain ⟨b,h,he⟩ := ((test_iff ha).mp ht).realized ha
  have hw : witness a t = b := by
    funext i
    rw [witness,round_center ha ht.1 h he]
    omega
  rw [hw]
  exact ⟨ha,h,ht.1,he⟩

open IntermediateField in
/-- Global exclusion, with no ceiling, periodicity or coprimality hypothesis. -/
theorem test_transcendental (ha : Word a) (ht : Test a t) : Transcendental ℚ t := by
  intro halg
  let E := ℚ⟮t⟯
  let : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional halg.isIntegral
  let : NumberField E := NumberField.of_module_finite ℚ E
  exact (test_data ha ht).impossible E.val.toRingHom ⟨t,mem_adjoin_simple_self _ _⟩ rfl

theorem no_test_algebraic (ha : Word a) (ht : IsAlgebraic ℚ t) : ¬ Test a t :=
  fun h => test_transcendental ha h ht

theorem test_wave_transcendental (ha : Word a) (ht : Test a t) (i : ℕ) :
    Transcendental ℚ (wave a i t) := by
  intro halg
  apply (test_transcendental ha ht).pow (show 0 < 2^i by positivity)
  have he := halg.mul (isAlgebraic_natCast (R := ℚ) (A := ℝ) (scale a i))
  rwa [wave,div_mul_cancel₀ _ (by exact_mod_cast (ha.scale_pos i).ne')] at he

theorem test_power_irrational (ha : Word a) (ht : Test a t) {m : ℕ} (hm : 0 < m) :
    Irrational (t^m) := ((test_transcendental ha ht).pow hm).irrational

theorem unrestricted_transcendental :
    (type_of% @Erdos282.erdos_282) ↔
      ∀ t : ℝ, Transcendental ℚ t → ∀ k : ℕ, k ≤ ⌊t⌋₊ →
        Word (symbols t k) → ¬ Test (symbols t k) t := by
  rw [unrestricted_explicit]
  exact ⟨fun h t _ => h t,fun h t k hk ha ht => h t (test_transcendental ha ht) k hk ha ht⟩

end OddGreedy.PowerTest

/- Finite real windows with rational initial values -/

namespace OddGreedy.PowerTest.Moving
open Filter Hyperreal Mahler
noncomputable section
set_option maxHeartbeats 1300000

/-- Integer germs without the growth restriction on coefficients. -/
def whole : Subring ℝ* where
  carrier := {x | ∃ v : ℕ → ℤ, ofSeq (fun n => (v n : ℝ)) = x}
  one_mem' := ⟨fun _ => 1,by simp; rfl⟩
  zero_mem' := ⟨fun _ => 0,by simp; rfl⟩
  add_mem' := by
    rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨fun n => v n + w n,by simp; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
    exact ⟨fun n => v n * w n,by simp; rfl⟩
  neg_mem' := by
    rintro _ ⟨v,rfl⟩
    exact ⟨fun n => -v n,by simp; rfl⟩

lemma whole_nat (f : ℕ → ℕ) : ofSeq (fun n => (f n:ℝ)) ∈ whole :=
  ⟨fun n => f n,by simp⟩

lemma clear_expr {N : ℕ} {c : Box N → ℝ*} {x y d : ℝ*}
    (hc : ∀ j, c j ∈ integers) (hx : x ∈ whole) (hd : d ∈ whole) (hy : d*y ∈ whole) :
    d^N * expression c x y ∈ whole := by
  rw [expression,Finset.mul_sum]
  apply Subring.sum_mem
  intro j _
  have hj : c j ∈ whole := (hc j).2
  have hk : j.1.val + (N - j.1.val) = N := Nat.add_sub_of_le (Nat.le_of_lt_succ j.1.isLt)
  convert mul_mem hj (mul_mem (mul_mem (pow_mem hy j.1.val) (pow_mem hd (N-j.1.val)))
    (pow_mem hx j.2.val)) using 1
  rw [mul_pow,mul_right_comm (d^_),← pow_add,hk]
  ring

lemma Frame.no_rational {a b : ℕ → ℕ} {f g : ℕ → ℝ*} (h : Frame a f g)
    (hb : Chain a b) (r : ℕ) (hf : ∀ s, f s ∈ whole)
    (hd : ∀ s, ∃ d ∈ whole, 0 < d ∧ d ≤ f s ^ r ∧ d*g s ∈ whole) : False := by
  let N := r+4
  apply h.incompatible hb (N := N)
  intro s
  obtain ⟨c,⟨j,hj⟩,hc,hs⟩ := h.small_form r s
  let v : Box N → F := fun j => ⟨c j,1,one_mem _,one_ne_zero,by rw [one_mul]; exact hc j⟩
  refine ⟨v,⟨j,fun he => hj (congrArg Subtype.val he)⟩,?_⟩
  change expression c (f s) (g s) = 0
  obtain ⟨d,hd',hp,hle,hw⟩ := hd s
  let e := expression c (f s) (g s)
  have hx := h.one s
  have hx0 := zero_le_one.trans hx
  have ht : Slow (f s * (d^N * e)) := by
    apply hs.abs.down
    rw [← mul_assoc,abs_mul,abs_mul (f s ^ _) _,pow_succ' (f s) (r*(r+4)),
      abs_of_nonneg (by positivity : 0 ≤ f s * d^N),
      abs_of_nonneg (by positivity : 0 ≤ f s * f s^(r*(r+4))),pow_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp.le hle _) (zero_le_one.trans hx)) (abs_nonneg _)
  have hu := lower hx (Nat.zero_le 1) (u := d^N * e) (by rwa [pow_one])
  rw [pow_zero,one_mul] at hu
  by_contra hn
  have hv := int_bound (x := d^N*e) ⟨hu,clear_expr hc (hf s) hd' hw⟩
    (mul_ne_zero (pow_ne_zero _ hp.ne') hn)
  exact h.big s (ht.abs.down (by rw [abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) hv))

end
end OddGreedy.PowerTest.Moving
