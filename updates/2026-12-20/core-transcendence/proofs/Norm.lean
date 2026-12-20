import Expansion

/-!
# Vanishing in a fixed number field with varying small coefficients

The estimates here are pointwise. A single choice of r works at every
shift and for every bidegree. Only at the end do we take the ultrapower.
-/

namespace OddGreedy.PowerTest.Moving
open Filter Hyperreal Mahler NumberField
noncomputable section
set_option maxHeartbeats 1400000

variable {a b : ℕ → ℕ} {t : ℝ} {N : ℕ}

lemma scale_bound (ha : Word a) (i : ℕ) :
    4 * cap a i * scale a i ≤ (4 * a 0)^(2^i) := by
  induction i with
  | zero => simp [cap,scale]
  | succ i ih =>
    rw [pow_succ (2:ℕ) i,pow_mul,scale,cap_succ]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    calc
      _ ≤ 4*(2*cap a i)*(2*cap a i*scale a i^2) := by gcongr; exact ha.bound _
      _ = _ := by ring

variable {K : Type*} [Field K] [NumberField K]

lemma norm_test (σ : K →+* ℝ) {y : K} {D x : ℕ} {R : ℝ}
    (hR : 1 ≤ R) (hi : IsIntegral ℤ ((D:K)*y)) (hp : D ≠ 0) (hd : (D:ℝ) ≤ R)
    (hy : house y ≤ R^2) (hx : (x:ℝ) ≤ R) {c : Box N → ℤ}
    (hc : ∑ j, |(c j:ℝ)| ≤ R^N)
    (hs : |(R^(1+5*(Module.finrank ℚ K - 1)))^N * form c (σ y) x| < 1) :
    form c (σ y) x = 0 := by
  let n := Module.finrank ℚ K - 1
  let V := R^N
  let W := form c y x
  let A := (D:K)^N * W
  have hD : (D:ℝ)^N ≤ V := pow_le_pow_left₀ (by positivity) hd _
  have hv : 0 ≤ V := pow_nonneg (zero_le_one.trans hR) _
  have hA : house A ≤ V^5 := by
    refine (house_mul_le _ _).trans ?_
    rw [pow_succ' V 4]
    exact mul_le_mul ((house_pow_le _ _).trans (by rw [house_nat]; exact hD))
      (form_house hR hc hy hx) (house_nonneg _) hv
  have hiA : IsIntegral ℤ A := by
    simpa only [one_mul,pow_one,Nat.cast_zero,sub_zero] using form_integral c hi 0 1 x
  have ew : σ W = form c (σ y) x := form_map σ c y x
  by_contra he
  have hw : W ≠ 0 := fun e => he (by rw [← ew,e,map_zero])
  have hn : A ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp)) hw
  have hu := (one_norm hiA hn).trans (norm_norm_le_norm_mul_house_pow A (Complex.ofRealHom.comp σ))
  rw [RingHom.comp_apply,Complex.ofRealHom_eq_coe,Complex.norm_real,Real.norm_eq_abs] at hu
  have σA : σ A = (D:ℝ)^N * σ W := by simp only [A,map_mul,map_pow,map_natCast]
  rw [σA,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (D:ℝ)^N)] at hu
  have hbound : 1 ≤ (V*|σ W|)*(V^5)^n :=
    hu.trans (mul_le_mul (mul_le_mul_of_nonneg_right hD (abs_nonneg _))
      (pow_le_pow_left₀ (house_nonneg _) hA n) (pow_nonneg (house_nonneg _) _) (by positivity))
  apply hs.not_ge
  have hr := zero_le_one.trans hR
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (R^(1+5*(Module.finrank ℚ K - 1)))^N),← ew]
  refine hbound.trans (le_of_eq ?_)
  unfold V n
  ring

theorem Data.norm (h : Data a b t) (σ : K →+* ℝ) (z : K) (hz : σ z = t) :
    ∃ r : ℕ, ∀ {N : ℕ}, 0 < N → ∀ (i : ℕ) (c : Box N → ℤ),
      ∑ j, |(c j:ℝ)| ≤ (2:ℝ)^(2^i) →
      |(r:ℝ)^(2^i*N) * form c (wave a i t) (b i)| < 1 →
      form c (wave a i t) (b i) = 0 := by
  obtain ⟨d,hd,u,hu,_⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow z
  have hi : IsIntegral ℤ ((d:K)*z) := hu.symm ▸ (show IsIntegral ℤ (u:K) from u.2)
  obtain ⟨C,hC⟩ := exists_nat_gt (max (max 2 ((d*(4*a 0):ℕ):ℝ)) (max (house z) t))
  obtain ⟨hl,hr⟩ := max_lt_iff.mp hC
  obtain ⟨h₂,h₁⟩ := max_lt_iff.mp hl
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp hr
  refine ⟨C^(1+5*(Module.finrank ℚ K - 1)),fun {N} hN i c hc hs => ?_⟩
  let s := 2^i
  let R := (C:ℝ)^s
  let q := scale a i
  let y := z^s / (q:K)
  let D := d^s * q
  have hp : 0 < q := h.word.scale_pos i
  have he : σ y = wave a i t := by rw [show y = z^s/q by rfl,map_div₀,map_pow,map_natCast,hz]; rfl
  have hR : 1 ≤ R := one_le_pow₀ (by linarith)
  have hy : (D:K)*y = ((d:K)*z)^s := by
    have hq : (q:K) ≠ 0 := by exact_mod_cast hp.ne'
    unfold D y
    push_cast
    rw [mul_pow]
    field_simp
  have hb : (D:ℝ) ≤ R := by
    have hh := (h.word.pos i).trans_le (h.word.bound i)
    have hq : q ≤ (4*a 0)^s := le_trans (Nat.le_mul_of_pos_left _ (show 0 < 4*cap a i by omega))
      (scale_bound h.word _)
    have hh' : D ≤ C^s := by
      refine (Nat.mul_le_mul_left _ hq).trans ?_
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by exact_mod_cast h₁.le) _
    unfold R
    exact_mod_cast hh'
  have hw : house y ≤ R^2 := by
    have hq : (q:K) ≠ 0 := by exact_mod_cast hp.ne'
    calc
      _ ≤ (q:ℝ) * house y := le_mul_of_one_le_left (house_nonneg _) (by exact_mod_cast hp)
      _ = house (z^s) := by rw [← house_nat_mul]; unfold y; rw [mul_div_cancel₀ _ hq]
      _ ≤ R := (house_pow_le _ _).trans (pow_le_pow_left₀ (house_nonneg _) h₃.le s)
      _ ≤ R^2 := le_self_pow₀ hR (by decide)
  rw [← he]
  refine norm_test (D := D) (y := y) σ hR (by rw [hy]; exact hi.pow _) (by unfold D; positivity) hb hw
    ((h.upper i).trans (pow_le_pow_left₀ h.pos h₄.le s))
    (hc.trans ((pow_le_pow_left₀ (by norm_num) h₂.le s).trans (le_self_pow₀ hR hN.ne'))) ?_
  rw [← he,Nat.cast_pow] at hs
  convert hs using 3
  unfold R s
  ring

lemma Slow.tiny {y : ℝ*} (h : Slow y) (s : ℕ) :
    |y| < ofSeq (fun n => (2:ℝ)^(2^(n+s))) := by
  obtain ⟨k,hk⟩ := h
  refine hk.trans_lt ?_
  apply (ofSeq_lt_ofSeq (f := fun n => ((2:ℝ)^n)^k)).mpr
  apply Eventually.filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [eventually_ge_atTop (2*(k+1))] with n hn
  rw [← pow_mul]
  exact pow_lt_pow_right₀ (by norm_num) ((exponent k n hn).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n s)))

lemma scale_clear (ha : Word a) (hb : Chain a b) (r i N : ℕ) :
    (r:ℝ)^(2^i*N) ≤ (b i:ℝ)^(r*N) := by
  have hh := (ha.pos i).trans_le (ha.bound i)
  have he : 2^(2^i) ≤ b i := (Nat.le_mul_of_pos_left _ (show 0 < 2*cap a i by omega)).trans
    (growth ha hb i)
  have hr : (r:ℝ) ≤ 2^r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
  have ht : (2:ℝ)^(2^i) ≤ b i := by exact_mod_cast he
  rw [pow_mul,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ ((2:ℝ)^r)^(2^i) := pow_le_pow_left₀ (by positivity) hr _
    _ = ((2:ℝ)^(2^i))^r := by rw [← pow_mul,mul_comm,pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ht _

lemma form_seq (a b : ℕ → ℕ) (t : ℝ) (s : ℕ) (c : ℕ → Box N → ℤ) :
    expression (fun j => ofSeq (fun n => (c n j:ℝ))) (B b s) (Z a t s) =
    ofSeq (fun n => form (c n) (wave a (n+s) t) (b (n+s))) := by
  exact sum_seq Finset.univ (fun j n =>
    (c n j:ℝ) * (wave a (n+s) t ^ j.1.val * (b (n+s):ℝ)^j.2.val))

lemma Data.vanish (h : Data a b t) (σ : K →+* ℝ) (z : K) (hz : σ z = t) :
    ∃ N, ∀ s, ∃ c : Box N → F, (∃ j, c j ≠ 0) ∧
      ∑ j, algebraMap F ℝ* (c j) * (Z a t s ^ j.1.val * B b s ^ j.2.val) = 0 := by
  obtain ⟨r,hr⟩ := h.norm σ z hz
  let N := r+4
  refine ⟨N,fun s => ?_⟩
  obtain ⟨c,⟨j,hj⟩,hc,hs⟩ := h.frame.small_form r s
  let v : Box N → F := fun j => ⟨c j,1,one_mem _,one_ne_zero,by rw [one_mul]; exact hc j⟩
  refine ⟨v,⟨j,fun he => hj (congrArg Subtype.val he)⟩,?_⟩
  change expression c (B b s) (Z a t s) = 0
  choose w hw using fun j => (hc j).2
  let d : ℕ → Box N → ℤ := fun n j => w j n
  have hed : c = (fun j => ofSeq (fun n => (d n j:ℝ))) := funext fun i => (hw i).symm
  have hh : |B b s ^ (r*N) * expression c (B b s) (Z a t s)| < 1 := by
    by_contra! hh
    apply B_big h.word h.chain s
    rw [pow_succ',mul_assoc] at hs
    apply hs.abs.down
    rw [abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) hh
  rw [hed,form_seq] at hh ⊢
  have hsmall : ∀ᶠ n in U, |(b (n+s):ℝ)^(r*N) *
      form (d n) (wave a (n+s) t) (b (n+s))| < 1 := by
    apply (ofSeq_lt_ofSeq (g := fun _ => 1)).mp
    rw [← abs_seq]
    exact hh
  have hsum : ∀ᶠ n in U, ∑ j, |(d n j:ℝ)| ≤ (2:ℝ)^(2^(n+s)) := by
    have hv := (slow_sum Finset.univ fun i => (hc i).1.abs).tiny s
    have hl := (le_abs_self _).trans hv.le
    rw [hed] at hl
    simp only [abs_seq,sum_seq] at hl
    exact ofSeq_le_ofSeq.mp hl
  apply (eq_seq (g := fun _ => 0)).mpr
  filter_upwards [hsmall,hsum] with n hn hk
  apply hr (show 0 < N by unfold N; omega) _ _ hk
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)^(2^(n+s)*N))]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b (n+s):ℝ)^(r*N))] at hn
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (scale_clear h.word h.chain _ _ _) (abs_nonneg _)) hn

end
end OddGreedy.PowerTest.Moving
