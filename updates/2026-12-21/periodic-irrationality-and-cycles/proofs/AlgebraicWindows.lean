import Alternation

/-!
# Moving algebraic approximations

The approximants may lie in different number fields at every observation.
Only the degree, a denominator and the house are controlled. The norm
estimate is applied before taking the ultrapower.
-/

namespace OddGreedy.PowerTest.Windows
open Filter Hyperreal NumberField Mahler Moving
noncomputable section
set_option maxHeartbeats 1400000

/-- A real image of an algebraic number with both a clearing denominator
and the maximum modulus of its conjugates bounded by H. -/
def Small (d : ℕ) (H y : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℝ) (z : K) (q : ℕ),
    σ z = y ∧ Module.finrank ℚ K ≤ d ∧ 0 < q ∧ (q:ℝ) ≤ H ∧
    IsIntegral ℤ ((q:K) * z) ∧ house z ≤ H

variable {d r : ℕ} {R x y : ℝ}

lemma Small.rational {p : ℤ} {q : ℕ} (hp : |(p:ℝ)/q| ≤ R)
    (hq : 0 < q) (hl : (q:ℝ) ≤ R) : Small 1 R ((p:ℝ)/q) := by
  let z := (p:ℚ)/q
  have he : (q:ℚ)*z = p := mul_div_cancel₀ _ (by positivity)
  refine ⟨ℚ,inferInstance,inferInstance,Rat.castHom ℝ,z,q,by simp [z],by simp,hq,hl,
    by rw [he]; exact isIntegral_intCast p,?_⟩
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < q by positivity)
  rw [← house_nat_mul,he,house_intCast,Int.cast_abs]
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < q)] at hp
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < q)).mp hp

lemma Small.push (h : Small d R y) (m Q : ℕ) (hq : 0 < Q)
    (hl : R^m * Q ≤ x) : Small d x (y^m/Q) := by
  obtain ⟨K,instK,instN,σ,z,q,rfl,hd,hp,hb,hi,hh⟩ := h
  have he : ((↑(q^m*Q)):K)*(z^m/Q) = ((q:K)*z)^m := by
    push_cast
    rw [mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast hq.ne' : (Q:K) ≠ 0),mul_pow]
  refine ⟨K,instK,instN,σ,z^m/Q,q^m*Q,by simp,hd,by positivity,?_,by rw [he]; exact hi.pow _,?_⟩
  · push_cast
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _) (by positivity)).trans hl
  have hu : (1:ℝ) ≤ Q := by exact_mod_cast hq
  calc
    _ ≤ Q * house (z^m/Q) := le_mul_of_one_le_left (house_nonneg _) hu
    _ = house (z^m) := by rw [← house_nat_mul,mul_div_cancel₀ _ (by exact_mod_cast hq.ne' : (Q:K) ≠ 0)]
    _ ≤ R^m := (house_pow_le _ _).trans (pow_le_pow_left₀ (house_nonneg _) hh _)
    _ ≤ _ := (le_mul_of_one_le_right (pow_nonneg ((house_nonneg _).trans hh) _) hu).trans hl

lemma Small.vanish (h : Small d R y) (hr : 1 ≤ R) {b N : ℕ} (hb : (b:ℝ) ≤ R)
    {c : Box N → ℤ} (hc : ∑ j, |(c j:ℝ)| ≤ R^N)
    (hs : |(R^(1+5*d))^N * form c y b| < 1) : form c y b = 0 := by
  obtain ⟨K,instK,instN,σ,z,q,rfl,hd,hp,hb',hi,hh⟩ := h
  apply norm_test σ hr hi hp.ne' hb' (hh.trans (le_self_pow₀ hr (by decide))) hb hc
  rw [abs_mul,abs_of_nonneg (pow_nonneg (pow_nonneg (zero_le_one.trans hr) _) _)] at hs ⊢
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by have := zero_le_one.trans hr; positivity) (pow_le_pow_right₀ hr (by omega)) _)
    (abs_nonneg _)) hs

/-- A family of approximants following the same word in successively
longer windows cannot have uniformly bounded degree and polynomial size. -/
theorem incompatible {v : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {g : ℕ → ℕ → ℝ}
    (hf : Frame v (fun s => ofSeq fun n => (f s n:ℝ)) (fun s => ofSeq (g s)))
    (hb : Alternating v) (d e : ℕ) (he : 1 ≤ e)
    (height : ∀ s n, (2:ℝ)^(2^(n+s)) ≤ f s n)
    (hg : ∀ s n, Small d ((f s n:ℝ)^e) (g s n)) : False := by
  let r := e*(1+5*d)
  let N := r+4
  apply parity_incompatible hf hb (N := N)
  intro s
  let X := ofSeq (fun n => (f s n:ℝ))
  obtain ⟨c,⟨j,hj⟩,hc,hs⟩ := hf.small_form r s
  let v' : Box N → F := fun j => ⟨c j,1,one_mem _,one_ne_zero,by rw [one_mul]; exact hc j⟩
  refine ⟨v',⟨j,fun he => hj (congrArg Subtype.val he)⟩,?_⟩
  change expression c X (ofSeq (g s)) = 0
  choose w hw using fun j => (hc j).2
  let u : ℕ → Box N → ℤ := fun n j => w j n
  have hed : c = (fun j => ofSeq (fun n => (u n j:ℝ))) := funext fun i => (hw i).symm
  have hh : |X ^ (r*N) * expression c X (ofSeq (g s))| < 1 := by
    by_contra! hh
    apply hf.big s
    rw [pow_succ',mul_assoc] at hs
    apply hs.abs.down
    rw [abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) hh
  have eq : expression c X (ofSeq (g s)) =
      ofSeq (fun n => form (u n) (g s n) (f s n)) := by
    rw [hed]
    exact sum_seq Finset.univ (fun j n =>
      (u n j:ℝ) * (g s n ^ j.1.val * (f s n:ℝ)^j.2.val))
  rw [eq] at hh ⊢
  have hsmall : ∀ᶠ n in U, |(f s n:ℝ)^(r*N) * form (u n) (g s n) (f s n)| < 1 := by
    apply (ofSeq_lt_ofSeq (g := fun _ => 1)).mp
    rw [← abs_seq]
    exact hh
  have hsum : ∀ᶠ n in U, ∑ j, |(u n j:ℝ)| ≤ (2:ℝ)^(2^(n+s)) := by
    have hv := (slow_sum Finset.univ fun i => (hc i).1.abs).tiny s
    have hl := (le_abs_self _).trans hv.le
    rw [hed] at hl
    simp only [abs_seq,sum_seq] at hl
    exact ofSeq_le_ofSeq.mp hl
  apply (eq_seq (g := fun _ => 0)).mpr
  filter_upwards [hsmall,hsum] with n hn hk
  have h₁ := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (height s n)
  have h₂ := le_self_pow₀ h₁ (by omega : e ≠ 0)
  apply (hg s n).vanish (h₁.trans h₂) h₂
    (((hk.trans (height s n)).trans h₂).trans (le_self_pow₀ (h₁.trans h₂) (by unfold N; omega)))
  rwa [← pow_mul,← pow_mul,← mul_assoc]

variable {a b : ℕ → ℕ} {t : ℝ}

lemma scale_le (h : Data a b t) (i : ℕ) : 4 * cap a i * scale a i ≤ b i := by
  refine (scale_bound h.word i).trans ?_
  have hu := (h.word.pos i).trans_le (h.word.bound i)
  refine (Nat.le_mul_of_pos_left _ (show 0 < 2*cap a i by omega)).trans ?_
  clear hu
  induction i with
  | zero =>
    refine le_trans ?_ (h.chain.adm 0).1
    have hh := Nat.pow_le_pow_right (h.word.pos 0) (by decide : 2 ≤ 3)
    norm_num [cap]
    nlinarith
  | succ i ih =>
    apply Nat.le_of_mul_le_mul_left _ (h.word.pos i)
    rw [h.chain.law,cap_succ,pow_succ (2:ℕ) i,pow_mul]
    calc
      _ ≤ cap a i * (2*(2*cap a i)*((4*a 0)^(2^i))^2) := Nat.mul_le_mul_right _ (h.word.bound i)
      _ = (2*cap a i*(4*a 0)^(2^i))^2 := by ring
      _ ≤ b i*b i := by rw [pow_two]; exact Nat.mul_le_mul ih ih
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

lemma size (h : Data a b t) (i : ℕ) :
    (2:ℝ)^(2^i) ≤ b i ∧ (2:ℝ) ≤ t^(2^i) ∧
    (scale a i:ℝ) ≤ t^(2^i) ∧ t^(2^i) ≤ (b i:ℝ)^3 := by
  have hu := (h.word.pos i).trans_le (h.word.bound i)
  have hf := (Nat.le_mul_of_pos_left (2^(2^i)) (show 0 < 2*cap a i by omega)).trans
    (Moving.growth h.word h.chain i)
  have hg : (2:ℝ)^(2^i) ≤ b i := by exact_mod_cast hf
  have he := (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (by positivity : 2^i ≠ (0:ℕ))).trans hg
  have hc : cap a i ≤ b i := by
    have h₁ := (h.chain.adm i).1
    have h₂ := le_self_pow₀ (show 1 ≤ cap a i from hu) (by decide : 3 ≠ 0)
    omega
  have ha : (a (i+1):ℝ) ≤ 2*b i := by
    exact_mod_cast (h.word.gap i).le.trans (Nat.mul_le_mul_left _ ((h.word.bound i).trans hc))
  have h₄ : (4:ℝ) ≤ b i := by
    have hw := (h.chain.adm i).1
    have hx : 0 < cap a i ^ 3 := pow_pos hu _
    exact_mod_cast (by omega : 4 ≤ b i)
  have hz : 1 ≤ wave a i t ∧ wave a i t ≤ (b i:ℝ)^2 := by
    obtain ⟨hl,hr⟩ := abs_le.mp (h.center i)
    have h₅ : (1:ℝ) ≤ a (i+1) := by exact_mod_cast h.word.pos _
    have h₆ : (2:ℝ)*(b i)+a (i+1)+1 ≤ 4*(b i) :=
      by have : (a (i+1):ℝ) + 1 ≤ 2*b i := by
           exact_mod_cast (h.word.gap i).trans_le (Nat.mul_le_mul_left _ ((h.word.bound i).trans hc))
         linarith
    constructor <;> nlinarith
  have hs : (scale a i:ℝ) ≤ b i := by
    exact_mod_cast (Nat.le_mul_of_pos_left _ (show 0 < 4*cap a i by omega)).trans (scale_le h i)
  refine ⟨hg,he.trans (h.upper _),?_⟩
  rw [show t^(2^i) = wave a i t * scale a i by
    rw [wave,div_mul_cancel₀ _ (by exact_mod_cast (h.word.scale_pos i).ne')],pow_succ]
  exact ⟨le_mul_of_one_le_left (by positivity) hz.1,mul_le_mul hz.2 hs (by positivity) (by positivity)⟩

end
end OddGreedy.PowerTest.Windows
