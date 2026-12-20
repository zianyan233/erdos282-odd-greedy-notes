import IntersectionDecode

/-!
# Finite-order rational polynomial approximations for the return powers

A remainder of order k means that multiplication by B^k gives a finite
limit. Only finite algebra and ordinary limits are needed.
-/

namespace OddGreedy.PowerTest.Mahler
open Filter Topology Polynomial
noncomputable section

def Conv (f : ℕ → ℝ) := ∃ l : ℝ, Tendsto f atTop (𝓝 l)
def val (B : ℕ → ℝ) (P : ℚ[X]) (i : ℕ) :=
  P.eval₂ (Rat.castHom ℝ) (B i)⁻¹
def Approx (B : ℕ → ℝ) (k : ℕ) (f : ℕ → ℝ) :=
  ∃ P : ℚ[X], Conv (fun i => B i ^ k * (f i - val B P i))

variable {B f g : ℕ → ℝ} {k : ℕ}
structure Base (B : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < B i
  inf : Tendsto B atTop atTop

lemma Conv.add (hf : Conv f) (hg : Conv g) : Conv fun i => f i + g i := by
  obtain ⟨_,h⟩ := hf
  obtain ⟨_,j⟩ := hg
  exact ⟨_,h.add j⟩

lemma Conv.sub (hf : Conv f) (hg : Conv g) : Conv fun i => f i - g i := by
  obtain ⟨_,h⟩ := hf
  obtain ⟨_,j⟩ := hg
  exact ⟨_,h.sub j⟩

lemma Conv.mul (hf : Conv f) (hg : Conv g) : Conv fun i => f i * g i := by
  obtain ⟨_,h⟩ := hf
  obtain ⟨_,j⟩ := hg
  exact ⟨_,h.mul j⟩

lemma constant (c : ℝ) : Conv fun _ => c := ⟨c,tendsto_const_nhds⟩

lemma Base.poly (h : Base B) (P : ℚ[X]) : Conv (val B P) :=
  ⟨_,(P.continuous_eval₂ (Rat.castHom ℝ)).continuousAt.tendsto.comp h.inf.inv_tendsto_atTop⟩

lemma Base.lower (h : Base B) {m : ℕ} (hm : m ≤ k)
    (hf : Conv fun i => B i ^ k * f i) : Conv fun i => B i ^ m * f i := by
  have ht : Conv (fun i => (B i)⁻¹ ^ (k-m)) := ⟨_,h.inf.inv_tendsto_atTop.pow _⟩
  convert ht.mul hf using 1
  funext i
  have hb := (h.pos i).ne'
  rw [inv_pow,show B i ^ k = B i ^ (k-m) * B i ^ m by rw [← pow_add,Nat.sub_add_cancel hm]]
  field_simp

lemma Base.vanish (h : Base B) (hf : Conv fun i => B i ^ (k+1) * f i) :
    Tendsto (fun i => B i ^ k * f i) atTop (𝓝 0) := by
  obtain ⟨l,hl⟩ := hf
  have hh := h.inf.inv_tendsto_atTop.mul hl
  rw [zero_mul] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  have hb := (h.pos i).ne'
  dsimp
  rw [pow_succ]
  field_simp

lemma Approx.conv (h : Base B) (hf : Approx B k f) : Conv f := by
  obtain ⟨P,hP⟩ := hf
  have ht := h.lower (m := 0) (Nat.zero_le k) hP
  simp only [pow_zero,one_mul] at ht
  simpa only [sub_add_cancel] using ht.add (h.poly P)

lemma Approx.lower (h : Base B) (hf : Approx B k f) {m : ℕ} (hm : m ≤ k) :
    Approx B m f := by
  obtain ⟨P,hP⟩ := hf
  exact ⟨P,h.lower hm hP⟩

lemma exact_poly (B : ℕ → ℝ) (k : ℕ) (P : ℚ[X]) : Approx B k (val B P) :=
  ⟨P,by simpa only [sub_self,mul_zero] using constant 0⟩

lemma Approx.mul (h : Base B) (hf : Approx B k f) (hg : Approx B k g) :
    Approx B k (fun i => f i * g i) := by
  have hg' := hg.conv h
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  refine ⟨P*Q,?_⟩
  convert (hP.mul hg').add ((h.poly P).mul hQ) using 1
  funext i
  simp only [val,eval₂_mul]
  ring

lemma Approx.pow (h : Base B) (hf : Approx B k f) (n : ℕ) :
    Approx B k fun i => f i ^ n := by
  induction n with
  | zero => exact ⟨1,by simp [val]; exact constant 0⟩
  | succ n ih => simpa only [pow_succ] using ih.mul h hf

lemma Approx.const (B : ℕ → ℝ) (k : ℕ) (r : ℚ) : Approx B k (fun _ => (r : ℝ)) := by
  exact ⟨C r, by simp [val]; exact constant 0⟩

lemma Approx.inv (B : ℕ → ℝ) (k : ℕ) : Approx B k (fun i => (B i)⁻¹) := by
  exact ⟨X, by simp [val]; exact constant 0⟩

/-- One more coefficient of a square root, normalized to leading term 1. -/
lemma lift (h : Base B) (ht : Conv (fun i => B i * (f i - 1)))
    (hf : Approx B (k+1) f) (hs : Approx B (k+2) (fun i => f i ^ 2)) :
    Approx B (k+2) f := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hs
  have he := h.lower (show 1 ≤ k+1 by omega) hP
  simp only [pow_one] at he
  have hr := he.sub (ht.add ht)
  refine ⟨P + C (1/2) * (Q-P^2),?_⟩
  convert (constant (1/2)).mul ((hP.mul hr).add hQ) using 1
  funext i
  simp only [val,eval₂_add,eval₂_mul,eval₂_C,eval₂_sub,eval₂_pow,Rat.coe_castHom,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  ring

lemma root (h : Base B) (ht : Conv (fun i => B i * (f i - 1)))
    (hs : Approx B (k+1) (fun i => f i ^ 2)) : Approx B (k+1) f := by
  induction k with
  | zero =>
    refine ⟨1,?_⟩
    simpa [val] using ht
  | succ k ih =>
    exact lift h ht (ih (hs.lower h (by omega))) hs

lemma power_root (h : Base B) (ht : Conv (fun i => B i * (f i - 1))) (r : ℕ)
    (hs : Approx B (k+1) (fun i => f i ^ (2^r))) : Approx B (k+1) f := by
  induction r with
  | zero => simpa using hs
  | succ r ih =>
    have hc (n : ℕ) : Conv (fun i => B i * (f i ^ n - 1)) := by
      have hf : Conv f := by
        have hh := h.lower (show 0 ≤ 1 by decide)
          (f := fun i => f i - 1) (by simpa only [pow_one] using ht)
        simpa only [pow_zero,one_mul,sub_add_cancel] using hh.add (constant 1)
      induction n with
      | zero => simpa using constant 0
      | succ n hn =>
        convert (hn.mul hf).add ht using 1
        funext i
        rw [pow_succ]
        ring
    apply ih
    apply root h (hc _)
    simpa only [pow_succ (2:ℕ) r,pow_mul] using hs

variable {I : Type} [Fintype I]

lemma Conv.sum {a : I → ℕ → ℝ} (ha : ∀ j, Conv (a j)) :
    Conv fun i => ∑ j, a j i := by
  choose l hl using ha
  exact ⟨_, tendsto_finsetSum _ (fun j _ => hl j)⟩

/-- Vanish to order k by a homogeneous linear system over the rationals. -/
theorem auxiliary (h : Base B) (a : I → ℕ → ℝ) (ha : ∀ j, Approx B k (a j))
    (hd : k < Fintype.card I) :
    ∃ c : I → ℤ, (∃ j, c j ≠ 0) ∧
      Conv (fun i => B i ^ k * ∑ j, (c j : ℝ) * a j i) := by
  choose P hP using ha
  let v : I → Fin k → ℚ := fun j r => (P j).coeff r.val
  have hn : ¬LinearIndependent ℤ v := by
    rw [LinearIndependent.iff_fractionRing ℤ ℚ]
    intro hi
    have := hi.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at this
    omega
  obtain ⟨c,hc,he⟩ := Fintype.not_linearIndependent_iff.mp hn
  let F : ℚ[X] := ∑ j, C (c j : ℚ) * P j
  have hdv : X^k ∣ F := by
    apply X_pow_dvd_iff.mpr
    intro r hr
    have ht := congrFun hc ⟨r,hr⟩
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at ht
    simpa only [F,finsetSum_coeff,coeff_C_mul,v,zsmul_eq_mul] using ht
  obtain ⟨Q,hQ⟩ := hdv
  have hx (i : ℕ) : B i ^ k * ∑ j, (c j : ℝ) * val B (P j) i = val B Q i := by
    have hh := congrArg (fun p => val B p i) hQ
    simp only [F,val,eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,Rat.coe_castHom,
      Rat.cast_intCast] at hh ⊢
    rw [hh,inv_pow]
    have hb := (h.pos i).ne'
    field_simp
  have herr := Conv.sum (fun j => (constant (c j : ℝ)).mul (hP j))
  refine ⟨c,he,?_⟩
  convert herr.add (h.poly Q) using 1
  funext i
  rw [← hx,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end
end OddGreedy.PowerTest.Mahler
