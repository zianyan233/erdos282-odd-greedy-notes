import Auxiliary

/-!
# A field of moving rational coefficients

Work in the fixed ultrapower of the reals from Mathlib. The elements of
F are ratios of integer sequences of at most exponential growth. The
denominators and the real waves are larger than every such coefficient.
-/

namespace OddGreedy.PowerTest.Moving
open Filter Hyperreal Polynomial
noncomputable section
set_option maxHeartbeats 900000

abbrev U := (hyperfilter ℕ : Filter ℕ)

lemma eq_seq {f g : ℕ → ℝ} : ofSeq f = ofSeq g ↔ ∀ᶠ n in U, f n = g n :=
  Germ.coe_eq

lemma abs_seq (f : ℕ → ℝ) : |ofSeq f| = ofSeq fun n => |f n| := by
  rcases le_total (ofSeq f) 0 with h|h
  · rw [abs_of_nonpos h]
    exact eq_seq.mpr ((ofSeq_le_ofSeq.mp (show ofSeq f ≤ ofSeq (fun _ => 0) from h)).mono
      fun i hi => (abs_of_nonpos hi).symm)
  rw [abs_of_nonneg h]
  exact eq_seq.mpr ((ofSeq_le_ofSeq.mp (show ofSeq (fun _ => 0) ≤ ofSeq f from h)).mono
      fun i hi => (abs_of_nonneg hi).symm)

lemma sum_seq {I : Type} (s : Finset I) (v : I → ℕ → ℝ) :
    ∑ j ∈ s, ofSeq (v j) = ofSeq (fun n => ∑ j ∈ s, v j n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj,ih]
    rfl

def H := ofSeq fun n => (2:ℝ)^n

lemma H_ge : 2 ≤ H := by
  apply (ofSeq_le_ofSeq (f := fun _ => 2)).mpr
  apply Eventually.filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [eventually_ge_atTop 1] with i hi
  exact le_self_pow₀ (by norm_num) (by omega)

lemma H_one : 1 ≤ H := le_trans (by norm_num) H_ge

lemma H_pos : 0 < H := zero_lt_one.trans_le H_one

def Slow (x : ℝ*) := ∃ k : ℕ, |x| ≤ H^k

variable {x y : ℝ*}

lemma Slow.down (h : Slow y) (hl : |x| ≤ y) : Slow x := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hl.trans ((le_abs_self _).trans hk)⟩

lemma Slow.abs (h : Slow x) : Slow |x| := by simpa only [Slow,abs_abs] using h

lemma slow_one : Slow 1 := ⟨0,by simp⟩

lemma slow_zero : Slow 0 := slow_one.down (by simp)

lemma Slow.neg (h : Slow x) : Slow (-x) := by simpa only [Slow,abs_neg] using h

lemma Slow.add (h : Slow x) (g : Slow y) : Slow (x+y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  let k := max a b
  have hx := ha.trans (pow_le_pow_right₀ H_one (le_max_left a b))
  have hy := hb.trans (pow_le_pow_right₀ H_one (le_max_right a b))
  refine ⟨k+1,(abs_add_le _ _).trans ((add_le_add hx hy).trans ?_)⟩
  rw [← two_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right H_ge (pow_nonneg H_pos.le _)

lemma Slow.sub (h : Slow x) (g : Slow y) : Slow (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

lemma Slow.mul (h : Slow x) (g : Slow y) : Slow (x*y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a+b,by rw [abs_mul,pow_add]; exact mul_le_mul ha hb (abs_nonneg _) (pow_nonneg H_pos.le _)⟩

lemma Slow.pow (h : Slow x) (n : ℕ) : Slow (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact slow_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma slow_nat (n : ℕ) : Slow n := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact slow_zero
  | succ n ih => rw [Nat.cast_succ]; exact ih.add slow_one

lemma slow_sum {I : Type} (s : Finset I) {v : I → ℝ*} (h : ∀ j, Slow (v j)) :
    Slow (∑ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact slow_zero
  | @insert j s hj ih => rw [Finset.sum_insert hj]; exact (h j).add ih

def integers : Subring ℝ* where
  carrier := {x | Slow x ∧ ∃ v : ℕ → ℤ, ofSeq (fun n => (v n : ℝ)) = x}
  one_mem' := ⟨slow_one,fun _ => 1,by simp; rfl⟩
  zero_mem' := ⟨slow_zero,fun _ => 0,by simp; rfl⟩
  add_mem' := by
    rintro _ _ ⟨h,v,rfl⟩ ⟨g,w,rfl⟩
    exact ⟨h.add g,fun n => v n + w n,by simp; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨h,v,rfl⟩ ⟨g,w,rfl⟩
    exact ⟨h.mul g,fun n => v n * w n,by simp; rfl⟩
  neg_mem' := by
    rintro _ ⟨h,v,rfl⟩
    exact ⟨h.neg,fun n => -v n,by simp; rfl⟩

lemma int_bound (h : x ∈ integers) (hn : x ≠ 0) : 1 ≤ |x| := by
  obtain ⟨_,v,rfl⟩ := h
  rw [abs_seq]
  apply (ofSeq_le_ofSeq (f := fun _ => 1)).mpr
  have hv : ∀ᶠ n in U, (v n : ℝ) ≠ 0 := by
    have he : ¬ ∀ᶠ n in U, (v n : ℝ) = 0 :=
      fun he => hn ((eq_seq (g := fun _ => 0)).mpr he)
    apply Ultrafilter.frequently_iff_eventually.mp
    intro hbad
    exact he (hbad.mono (fun _ hh => not_not.mp hh))
  filter_upwards [hv] with i hi
  exact_mod_cast Int.one_le_abs (show v i ≠ 0 by exact_mod_cast hi)

def F : Subfield ℝ* where
  carrier := {x | ∃ d ∈ integers, d ≠ 0 ∧ d*x ∈ integers}
  one_mem' := ⟨1,one_mem _,one_ne_zero,by simp⟩
  zero_mem' := ⟨1,one_mem _,one_ne_zero,by simp⟩
  add_mem' := by
    rintro x y ⟨d,hd,hn,hx⟩ ⟨e,he,hm,hy⟩
    refine ⟨d*e,mul_mem hd he,mul_ne_zero hn hm,?_⟩
    rw [show d*e*(x+y) = e*(d*x)+d*(e*y) by ring]
    exact add_mem (mul_mem he hx) (mul_mem hd hy)
  neg_mem' := by
    rintro x ⟨d,hd,hn,hx⟩
    exact ⟨d,hd,hn,by rw [mul_neg]; exact neg_mem hx⟩
  mul_mem' := by
    rintro x y ⟨d,hd,hn,hx⟩ ⟨e,he,hm,hy⟩
    exact ⟨d*e,mul_mem hd he,mul_ne_zero hn hm,by rw [mul_mul_mul_comm]; exact mul_mem hx hy⟩
  inv_mem' := by
    rintro x ⟨d,hd,hn,hx⟩
    by_cases h : x = 0
    · exact ⟨1,one_mem _,one_ne_zero,by simp [h]⟩
    exact ⟨d*x,hx,mul_ne_zero hn h,by rw [mul_inv_cancel_right₀ h]; exact hd⟩

lemma slow_coef (x : F) : Slow (algebraMap F ℝ* x) := by
  obtain ⟨d,hd,hn,h⟩ := x.property
  exact h.1.abs.down (by
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (int_bound hd hn))

lemma common_den {I : Type} [Fintype I] (c : I → F) :
    ∃ d ∈ integers, d ≠ 0 ∧ ∀ j, d * algebraMap F ℝ* (c j) ∈ integers := by
  classical
  choose s hs hn hv using fun j => (c j).property
  refine ⟨∏ j, s j,Subring.prod_mem _ (fun i _ => hs i), Finset.prod_ne_zero_iff.mpr
    (fun i _ => hn i),fun j => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),mul_assoc]
  exact mul_mem (Subring.prod_mem _ fun i _ => hs i) (hv j)

lemma slow_poly (h : Slow x) (p : Polynomial F) : Slow (aeval x p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X]
    exact (slow_coef a).mul (h.pow n)

lemma faster (h : ¬ Slow x) : Transcendental F x := by
  have hu : 1 ≤ |x| := le_of_not_gt (fun hh => h (slow_one.down hh.le))
  have aux (p : Polynomial F) (hp : Slow (aeval x p)) : p = C (p.coeff 0) := by
    induction p using (measure (fun p : Polynomial F => p.natDegree)).wf.induction with
    | h p ih =>
      by_cases h₀ : p.natDegree = 0
      · exact eq_C_of_natDegree_eq_zero h₀
      have e : x * aeval x p.divX + algebraMap F ℝ* (p.coeff 0) = aeval x p := by
        simpa only [map_add,map_mul,aeval_X,aeval_C] using congrArg (aeval x) (X_mul_divX_add p)
      have hs : Slow (x * aeval x p.divX) := by
        rw [eq_sub_of_add_eq e]
        exact hp.sub (slow_coef _)
      have ht : Slow (aeval x p.divX) := hs.abs.down (by
        rw [abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) hu)
      have hi := ih p.divX (by
        change p.divX.natDegree < p.natDegree
        rw [natDegree_divX_eq_natDegree_tsub_one]; omega) ht
      rw [hi,aeval_C] at hs
      by_cases hc : p.divX.coeff 0 = 0
      · exact divX_eq_zero_iff.mp (by rw [hi,hc,map_zero])
      exfalso
      apply h
      have hh := hs.mul (slow_coef (p.divX.coeff 0)⁻¹)
      rwa [map_inv₀,mul_inv_cancel_right₀ ((_root_.map_ne_zero _).mpr hc)] at hh
  apply transcendental_iff.mpr
  intro p hp
  have he := aux p (hp.symm ▸ slow_zero)
  rw [he,aeval_C] at hp
  rw [he,(algebraMap F ℝ*).injective (hp.trans (map_zero _).symm),map_zero]

lemma exponent (k n : ℕ) (hn : 2*(k+1) ≤ n) : n*k < 2^n := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [mul_comm 2 (k+1),pow_mul]
    have := Nat.lt_two_pow_self (n := k)
    rw [pow_succ 2 k]
    nlinarith
  | succ n hn ih =>
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := n)
    nlinarith

def clock (s n : ℕ) : ℕ := 2^(n+s)
def B (b : ℕ → ℕ) (s : ℕ) := ofSeq fun n => (b (n+s):ℝ)
def Z (a : ℕ → ℕ) (t : ℝ) (s : ℕ) := ofSeq fun n => wave a (n+s) t

variable {a b : ℕ → ℕ} {t : ℝ}

lemma growth (ha : Word a) (hb : Chain a b) (n : ℕ) :
    2 * cap a n * 2^(2^n) ≤ b n := by
  induction n with
  | zero =>
    refine le_trans ?_ (hb.adm 0).1
    have hh := le_self_pow₀ (show 1 ≤ cap a 0 from (ha.pos 0).trans_le (ha.bound 0))
      (show 3 ≠ 0 by decide)
    norm_num
    omega
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (ha.pos n)
    rw [hb.law,cap_succ,pow_succ (2:ℕ) n,pow_mul]
    calc
      _ ≤ cap a n * (2*(2*cap a n)*(2^(2^n))^2) := Nat.mul_le_mul_right _ (ha.bound n)
      _ = (2 * cap a n * 2^(2^n))^2 := by ring
      _ ≤ b n * b n := by rw [pow_two]; exact Nat.mul_le_mul ih ih
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

lemma B_big (ha : Word a) (hb : Chain a b) (s : ℕ) : ¬ Slow (B b s) := by
  rintro ⟨k,hk⟩
  apply (le_trans (le_abs_self _) hk).not_gt
  apply (ofSeq_lt_ofSeq (f := fun n => ((2:ℝ)^n)^k)).mpr
  apply Eventually.filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [eventually_ge_atTop (2*(k+1))] with n hn
  rw [← pow_mul]
  have hh := (ha.pos (n+s)).trans_le (ha.bound (n+s))
  have hg := (Nat.le_mul_of_pos_left (2^(2^(n+s))) (show 0 < 2*cap a (n+s) by omega)).trans
    (growth ha hb _)
  exact_mod_cast (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ))
    ((exponent k n hn).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n s)))).trans_le hg

lemma B_one (hb : Chain a b) (s : ℕ) : 1 ≤ B b s := by
  apply (ofSeq_le_ofSeq (f := fun _ => 1)).mpr
  exact Eventually.of_forall fun n => by exact_mod_cast (hb.adm (n+s)).2.1.pos

lemma letter_mem (ha : Word a) (s : ℕ) : B a s ∈ integers := by
  refine ⟨?_,fun n => (a (n+s) : ℤ),by simp [B]⟩
  have hs : Slow (H * (2^s * (a 0:ℝ*))) :=
    (show Slow H from ⟨1,by rw [abs_of_pos H_pos,pow_one]⟩).mul
      (((show Slow 2 by simpa using slow_nat 2).pow s).mul (slow_nat _))
  apply hs.down
  rw [B,abs_seq]
  apply (ofSeq_le_ofSeq (g := fun n => 2^n * (2^s * (a 0:ℝ)))).mpr
  apply Eventually.of_forall
  intro n
  rw [abs_of_nonneg (by positivity),← mul_assoc,← pow_add]
  exact_mod_cast ha.bound (n+s)

def letter (a : ℕ → ℕ) (ha : Word a) (s : ℕ) : F :=
  ⟨B a s,1,one_mem _,one_ne_zero,by rw [one_mul]; exact letter_mem ha s⟩

lemma letter_ne (ha : Word a) (s : ℕ) : letter a ha s ≠ 0 := by
  have h : 0 < B a s := by
    apply (ofSeq_lt_ofSeq (f := fun _ => 0)).mpr
    exact Eventually.of_forall fun n => by exact_mod_cast ha.pos (n+s)
  exact fun he => h.ne' (congrArg Subtype.val he)

end
end OddGreedy.PowerTest.Moving
