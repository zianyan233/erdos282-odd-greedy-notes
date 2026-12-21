import UnitWindows
import Global
import Box42

/-! Extended from ref-lane1-cycles. -/

/-
# Branch counting with only the parity condition

The limiting word of a sequence of longer and longer windows need not
come with an infinite integer orbit. Here we adapt pair, many and
Frame.incompatible from the reference CriticalValues and Global modules
to their actual arithmetic requirement, alternating parity.
-/

namespace OddGreedy.PowerTest.Windows
open Polynomial Polynomial.Bivariate Curves Mahler Moving Filter
noncomputable section
set_option maxHeartbeats 1200000

variable {a : ℕ → ℕ} {f g : ℕ → ℝ*}

def Alternating (a : ℕ → ℕ) := ∀ i, (a i+a (i+1))%2 = 1

lemma parity_pair (hb : Alternating a) (i : ℕ) :
    ∃ j, 2*i ≤ j ∧ j < 2*i+2 ∧ selected a j := by
  have hh : (∀ᶠ n in U, 2 ∣ a (n+2*i)) ∨ (∀ᶠ n in U, 2 ∣ a (n+(2*i+1))) := by
    apply Ultrafilter.eventually_or.mp
    exact Eventually.of_forall fun n => by rw [← Nat.add_assoc]; have := hb (n+2*i); omega
  have ho (j : ℕ) (h : ∀ᶠ n in U, 2 ∣ a (n+j)) : selected a j := by
    filter_upwards [h] with n hn
    exact ⟨hn,Nat.odd_iff.mpr (by have := hb (n+j); omega)⟩
  rcases hh with h|h
  · exact ⟨_,le_rfl,by omega,ho _ h⟩
  exact ⟨_,by omega,by omega,ho _ h⟩

lemma parity_many (ha : Word a) (hb : Alternating a) (m : ℕ) :
    ∃ S : Finset (AlgebraicClosure F), S.card = m ∧ ∀ y ∈ S, ∃ x,
      aeval x (block (letter a ha) (2*m)) = y ∧
      aeval x (derivative (block (letter a ha) (2*m))) = 0 := by
  classical
  choose j hj hk hs using parity_pair hb
  let f := algebraMap F (AlgebraicClosure F)
  let v := fun i : Fin m => f (pushed (letter a ha) (j i.val) (2*m))
  have hn (i l : Fin m) (h : i < l) : v i ≠ v l := by
    intro he
    have h₁ := hk i
    have h₂ := hj l
    have h₃ := hk l
    exact disjoint ha (by omega : j i < j l) (by omega : j l < 2*m)
      (hs i) (hs l) (f.injective he)
  have hi : Function.Injective v := by
    intro i l he
    rcases lt_trichotomy i l with h|h|h
    · exact (hn i l h he).elim
    · exact h
    · exact (hn l i h he.symm).elim
  refine ⟨Finset.univ.image v,by rw [Finset.card_image_of_injective _ hi,Finset.card_univ,
    Fintype.card_fin],?_⟩
  intro y hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  exact hit (letter a ha) (letter_ne ha) (j i) (2*m) (by have := hk i; omega)

lemma parity_incompatible (h : Frame a f g) (hb : Alternating a) {N : ℕ}
    (hN : ∀ s, ∃ c : Box N → F, (∃ j, c j ≠ 0) ∧
      ∑ j, algebraMap F ℝ* (c j) * (g s ^ j.1.val * f s ^ j.2.val) = 0) : False := by
  have curves (s : ℕ) : ∃ A : (↥F)[X][Y], Irreducible A ∧
      aevalAeval (f s) (g s) A = 0 ∧ (swap A).natDegree ≤ N ∧ A.natDegree ≤ N := by
    obtain ⟨c,hc,hv⟩ := hN s
    exact Curves.extract hc hv
  obtain ⟨A,hA,hA₀,_⟩ := curves 0
  let m := (exceptional A).natDegree + (N+N)*N + 1
  obtain ⟨D,hD,hD₀,h₁,h₂⟩ := curves (2*m)
  obtain ⟨S,hs,hh⟩ := parity_many h.word hb m
  obtain ⟨c,hc,he⟩ := h.wave_eval (2*m)
  have ht (i) := faster (h.big i)
  have hu := Curves.count _ _ (ht 0) (h.Z_far 0) hA hA₀ hD h₁ h₂
    (block (letter a h.word) (2*m)) (2^(2*m)) (by positivity) c hc
    (by rw [h.block_eval]; exact ht _) (by rw [h.block_eval,he]; exact hD₀) S hh
  rw [hs] at hu
  exact Nat.not_succ_le_self _ hu

end
end OddGreedy.PowerTest.Windows


/-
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


/-
# Uniform bounds for all dyadic powers on eventually periodic words

Starts with bounded symbol have a uniform exponent, even across
different words. The original scales through the prefix are retained.
-/

namespace OddGreedy.PowerTest.Windows
open Filter Hyperreal Moving Box42
noncomputable section
set_option maxHeartbeats 1600000

variable {a b v : ℕ → ℕ} {t : ℝ}

lemma suffix (h : Data a b t) (i : ℕ) (hv : tail a i = v) :
    Word v ∧ Chain v (tail b i) := by
  subst v
  refine ⟨⟨fun k => h.word.pos _,fun k => h.word.gap _⟩,fun k => ⟨?_,(h.chain.adm _).2⟩,
    fun k => h.chain.law _⟩
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)) (h.chain.adm (i+k)).1
  have hc := Nat.mul_le_mul_left (2^k) (h.word.bound i)
  unfold cap tail at *
  rw [pow_add]
  simpa only [Nat.add_zero,mul_left_comm,mul_comm,mul_assoc] using hc

lemma aligned (h : Data a b t) (i : ℕ) (hv : tail a i = v) (k : ℕ) :
    v k * b (i+(k+1)) = b (i+k) * (b (i+k) + v (k+1)) := by
  subst v
  exact h.chain.law _

def shifted (a : ℕ → ℕ) (i k : ℕ) (y : ℝ) := y^(2^k)/scale a (i+k)

lemma squared (ha : Word a) (i : ℕ) (hv : tail a i = v) (k : ℕ) (y : ℝ) :
    shifted a i k y ^ 2 = 2 * (v k:ℝ) * shifted a i (k+1) y := by
  subst v
  have hx : (a (i+k):ℝ) ≠ 0 := by exact_mod_cast (ha.pos _).ne'
  have hs : (scale a (i+k):ℝ) ≠ 0 := by exact_mod_cast (ha.scale_pos _).ne'
  unfold shifted tail
  rw [← Nat.add_assoc,scale,pow_succ (2:ℕ) k,pow_mul]
  push_cast
  field_simp

lemma near (h : Data a b t) (i k N : ℕ) (hk : k ≤ N) {y : ℝ}
    (hy : |t^(2^i)-y| * (t^(2^i))^(2*2^N) ≤ 1) :
    |shifted a i k y - 2*(b (i+k):ℝ) - a (i+k+1)| ≤ 2 := by
  let x := t^(2^i)
  have hx : 2 ≤ x := (size h i).2.1
  have hl : |x-y| ≤ 1 :=
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by linarith : 1 ≤ x))).trans hy
  have hu : |x|+1 ≤ x^2 := by rw [abs_of_nonneg (by linarith : 0 ≤ x)]; nlinarith
  have hv : |y| ≤ x^2 := by
    have := abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm] at this
    linarith
  have hp : |x^(2^k)-y^(2^k)| ≤ 1 := by
    rw [pow_mul] at hy
    exact (RationalWindows.stability hu hv _).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by nlinarith : 1 ≤ x^2) (Nat.pow_le_pow_right (by decide) hk))
      (abs_nonneg _)).trans hy)
  have hd : 1 ≤ (scale a (i+k):ℝ) := by exact_mod_cast h.word.scale_pos _
  have hh : |shifted a i k y - wave a (i+k) t| ≤ 1 := by
    rw [shifted,wave,pow_add,pow_mul,← sub_div,abs_div,abs_sub_comm,
      abs_of_pos (by linarith : 0 < (scale a (i+k):ℝ))]
    exact (div_le_self (abs_nonneg _) hd).trans hp
  rw [sub_sub]
  refine (abs_sub_le _ (wave a (i+k) t) _).trans ?_
  rw [← sub_sub]
  linarith [h.center (i+k)]

lemma push_height (h : Data a b t) (i k C d : ℕ) {y : ℝ}
    (hy : Small d ((t^(2^i))^C) y) :
    Small d ((b (i+k):ℝ)^(3*(C+1))) (shifted a i k y) := by
  obtain ⟨_,_,hs,hb⟩ := size h (i+k)
  apply hy.push _ _ (h.word.scale_pos _)
  rw [← pow_mul,mul_comm C,pow_mul,← pow_mul t,← pow_add,pow_mul _ 3,pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ (pow_nonneg h.pos _) hb _) (hs.trans hb)
    (by positivity) (by positivity)

lemma finite_value (u : ℕ → ℕ) (L : ℕ) (h : ∀ᶠ n in U, u n ≤ L) :
    ∃ x, ∀ᶠ n in U, u n = x := by
  induction L with
  | zero =>
    refine ⟨0,?_⟩
    filter_upwards [h] with n hn
    omega
  | succ L ih =>
    have hh : ∀ᶠ n in U, u n ≤ L ∨ u n = L+1 := by
      filter_upwards [h] with n hn
      omega
    rcases Ultrafilter.eventually_or.mp hh with hv|hv
    · exact ih hv
    exact ⟨_,hv⟩

/-- Select a subsequence of windows agreeing on ever longer prefixes.
The bound only concerns the first symbol of each window. -/
lemma cluster (u : ℕ → ℕ → ℕ) (hu : ∀ n, Word (u n)) (K : ℕ) (hk : ∀ n, u n 0 ≤ K)
    (hp : ∀ n, Alternating (u n)) :
    ∃ v, Word v ∧ Alternating v ∧ ∃ I : ℕ → ℕ, ∀ n,
      n ≤ I n ∧ ∀ k ≤ 2*n+1, u (I n) k = v k := by
  choose v hv using fun k => finite_value (fun n => u n k) (2^k*K)
    (Eventually.of_forall fun n => ((hu n).bound k).trans (Nat.mul_le_mul_left _ (hk n)))
  have word : Word v := by
    constructor
    · intro k
      obtain ⟨n,hn⟩ := (hv k).exists
      rw [← hn]
      exact (hu n).pos _
    intro k
    obtain ⟨n,hn,hm⟩ := ((hv k).and (hv (k+1))).exists
    rw [← hn,← hm]
    exact (hu n).gap _
  have parity : Alternating v := by
    intro k
    obtain ⟨n,hn,hm⟩ := ((hv k).and (hv (k+1))).exists
    rw [← hn,← hm]
    exact hp _ _
  have agree (N : ℕ) : ∀ᶠ n in U, ∀ k ≤ N, u n k = v k := by
    induction N with
    | zero => simpa using hv 0
    | succ N ih =>
      filter_upwards [ih,hv (N+1)] with n hn he
      intro k hk
      rcases hk.eq_or_lt with rfl|hl
      · exact he
      exact hn _ (by omega)
  have hex (n : ℕ) : ∃ m : ℕ, n ≤ m ∧ ∀ k ≤ 2*n+1, u m k = v k := by
    have ht : ∀ᶠ m in U, n ≤ m := (eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop
    exact (ht.and (agree (2*n+1))).exists
  exact ⟨v,word,parity,fun n => (hex n).choose,fun n => (hex n).choose_spec⟩

/-- Even for varying, nonperiodic words a single exponent works at
every index whose symbol is bounded by K. -/
theorem bounded_symbol (K C d : ℕ) :
    ∃ D : ℕ, ∀ a, Word a → ∀ t, Test a t → ∀ i, a i ≤ K → ∀ y,
      Small d ((t^(2^i))^C) y → 1 < |t^(2^i)-y| * (t^(2^i))^D := by
  by_contra! bad
  choose a ha t ht i hi y hy he using fun n : ℕ => bad (2*2^(2*n))
  let b n := witness (a n) (t n)
  have h (n) : Data (a n) (b n) (t n) := test_data (ha n) (ht n)
  have hu (n) := suffix (h n) (i n) rfl
  obtain ⟨v,hv,hp,I,hI⟩ := cluster (fun n => tail (a n) (i n)) (fun n => (hu n).1) K hi
    (fun n => alternates (hu n).1 (hu n).2)
  let f s n := b (I n) (i (I n)+(n+s))
  let g s n := shifted (a (I n)) (i (I n)) (n+s) (y (I n))
  have htall (s n : ℕ) : (2:ℝ)^(2^(n+s)) ≤ f s n :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_left (n+s) (i (I n))))).trans (size (h (I n)) _).1
  have hF : Frame v (fun s => ofSeq fun n => (f s n:ℝ)) (fun s => ofSeq (g s)) := by
    refine ⟨hv,?_,?_,?_,?_,?_⟩
    · intro s
      apply (ofSeq_le_ofSeq (f := fun _ => 1)).mpr
      exact Eventually.of_forall fun n => (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (htall s n)
    · intro s hs
      apply (hs.tiny s).not_ge
      exact (ofSeq_le_ofSeq.mpr (Eventually.of_forall (htall s))).trans (le_abs_self _)
    · intro s
      have hoff : Slow (ofSeq (g s) - 2 * ofSeq (fun n => (f s n:ℝ)) - B v (s+1)) := by
        apply (show Slow 2 by simpa using slow_nat 2).down
        change |ofSeq (fun n => g s n - 2*(f s n:ℝ) - v (n+s+1))| ≤ 2
        rw [abs_seq]
        apply (ofSeq_le_ofSeq (g := fun _ => 2)).mpr
        apply Eventually.filter_mono Nat.hyperfilter_le_atTop
        filter_upwards [eventually_ge_atTop s] with n hn
        have := (hI n).1
        rw [← (hI n).2 (n+s+1) (by omega)]
        exact near (h (I n)) _ _ (2*I n) (by omega : n+s ≤ 2*I n) (he (I n))
      simpa only [sub_add_cancel] using hoff.add (letter_mem hv (s+1)).1
    · intro s
      change ofSeq (fun n => (v (n+s):ℝ)*f (s+1) n) =
        ofSeq (fun n => (f s n:ℝ)*(f s n+(v (n+s+1):ℝ)))
      apply eq_seq.mpr
      apply Eventually.filter_mono Nat.hyperfilter_le_atTop
      filter_upwards [eventually_ge_atTop s] with n hn
      rw [← (hI n).2 (n+s) (by omega),← (hI n).2 (n+s+1) (by omega)]
      unfold f
      exact_mod_cast aligned (h (I n)) (i (I n)) rfl (n+s)
    · intro s
      change ofSeq (fun n => g s n ^ 2) = ofSeq (fun n => 2*(v (n+s):ℝ)*g (s+1) n)
      apply eq_seq.mpr
      apply Eventually.filter_mono Nat.hyperfilter_le_atTop
      filter_upwards [eventually_ge_atTop s] with n hn
      rw [← (hI n).2 (n+s) (by omega)]
      exact squared (ha (I n)) (i (I n)) rfl (n+s) _
  exact incompatible hF hp d (3*(C+1)) (Nat.succ_le_of_lt (by positivity))
    htall (fun s n => push_height (h (I n)) _ _ _ _ (hy (I n)))

theorem common_tail (ha : Word a) (v : ℕ → ℕ) (C d : ℕ) :
    ∃ D : ℕ, ∀ t, Test a t → ∀ i, tail a i = v → ∀ y,
      Small d ((t^(2^i))^C) y → 1 < |t^(2^i)-y| * (t^(2^i))^D := by
  obtain ⟨D,hD⟩ := bounded_symbol (v 0) C d
  exact ⟨D,fun t ht i he => hD a ha t ht i (by rw [← he]; exact le_rfl)⟩

def EventuallyPeriodic (a : ℕ → ℕ) := ∃ s p : ℕ, 0 < p ∧ ∀ i ≥ s, a (i+p) = a i

lemma finite_tails (hp : EventuallyPeriodic a) :
    ∃ L, ∀ i, ∃ j < L, tail a i = tail a j := by
  obtain ⟨s,p,hp,per⟩ := hp
  refine ⟨s+p,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < s+p
    · exact ⟨i,hi,rfl⟩
    obtain ⟨j,hj,he⟩ := ih (i-p) (by omega)
    refine ⟨j,hj,Eq.trans ?_ he⟩
    funext k
    unfold tail
    simpa only [show i-p+k+p = i+k by omega] using per (i-p+k) (by omega)

/-- Uniform separation even from bounded-degree algebraic numbers,
simultaneously at all dyadic scales of every passing parameter. -/
theorem algebraic_measure (ha : Word a) (hp : EventuallyPeriodic a) (C d : ℕ) :
    ∃ D : ℕ, ∀ t, Test a t → ∀ n : ℕ, ∀ y, Small d ((t^(2^n))^C) y →
      1 < |t^(2^n)-y| * (t^(2^n))^D := by
  obtain ⟨L,hL⟩ := finite_tails hp
  choose D hD using fun j => common_tail ha (tail a j) C d
  refine ⟨(Finset.range L).sup D,?_⟩
  intro t ht n y hy
  obtain ⟨j,hj,he⟩ := hL n
  have hx := (size (test_data ha ht) n).2.1
  exact (hD _ t ht n he y hy).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (Finset.le_sup (f := D) (Finset.mem_range.mpr hj)))
    (abs_nonneg _))

def Bound (C D : ℕ) (t : ℝ) :=
  ∀ n : ℕ, ∀ (p : ℤ) (q : ℕ), 0 < q → (q:ℝ) ≤ (t^(2^n))^C →
    1 < |t^(2^n)-(p:ℝ)/q| * (t^(2^n))^D

theorem test_dyadic_measure (ha : Word a) (hp : EventuallyPeriodic a) (C : ℕ) :
    ∃ D : ℕ, ∀ t, Test a t → ∀ n : ℕ, ∀ (p : ℤ) (q : ℕ), 0 < q → (q:ℝ) ≤ (t^(2^n))^C →
      1 < |t^(2^n)-(p:ℝ)/q| * (t^(2^n))^D := by
  obtain ⟨D,hD⟩ := algebraic_measure ha hp (C+2) 1
  refine ⟨D,?_⟩
  intro t ht n p q hq hl
  have hx := (size (test_data ha ht) n).2.1
  have hu : 1 ≤ t^(2^n) := by linarith
  by_contra! bad
  have he := (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hu)).trans bad
  apply (hD t ht n _ (Small.rational _ hq _)).not_ge bad
  · have hh := abs_sub_abs_le_abs_sub ((p:ℝ)/q) (t^(2^n))
    rw [abs_sub_comm,abs_of_nonneg (zero_le_one.trans hu)] at hh
    exact le_trans (by nlinarith : |(p:ℝ)/q| ≤ (t^(2^n))^2) (pow_le_pow_right₀ hu (by omega))
  exact hl.trans (pow_le_pow_right₀ hu (by omega))

lemma periodic_cycle (r : ℕ) : EventuallyPeriodic (cycle r) := by
  refine ⟨0,8,by decide,fun i _ => ?_⟩
  rw [show i+8 = 8*1+i by omega,Box42.phase]

theorem cycles_measure (C : ℕ) :
    ∃ D, ∀ r < 5, ∀ t, Test (cycle r) t → Bound C D t := by
  choose D hD using fun r : Fin 5 =>
    test_dyadic_measure (properties r r.isLt).1 (periodic_cycle r) C
  refine ⟨Finset.univ.sup D,?_⟩
  intro r hr t ht n p q hq hl
  have hx := (size (test_data (properties r hr).1 ht) n).2.1
  exact (hD ⟨r,hr⟩ t ht n p q hq hl).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (Finset.le_sup (f := D) (Finset.mem_univ (⟨r,hr⟩ : Fin 5))))
    (abs_nonneg _))

end
end OddGreedy.PowerTest.Windows


/-
# A polynomial value measure

Two mean value estimates give a nearby root, or a small value of the
derivative. Iteration costs at most a factorial in coefficient height.
A Cauchy bound on the conjugates then allows the moving norm argument.
-/

namespace OddGreedy.PowerTest.Windows
open Polynomial Set NumberField IntermediateField
noncomputable section
set_option maxHeartbeats 1500000

def heightAtMost (P : ℤ[X]) (H : ℝ) := ∀ i, |(P.coeff i:ℝ)| ≤ H

lemma crossing {F : ℝ → ℝ} (hf : Continuous F) {a b : ℝ} (hab : a ≤ b)
    (h : (F a ≤ 0 ∧ 0 ≤ F b) ∨ (F b ≤ 0 ∧ 0 ≤ F a)) :
    ∃ y ∈ Icc a b, F y = 0 := by
  rcases h with h|h
  · exact intermediate_value_Icc hab hf.continuousOn h
  exact intermediate_value_Icc' hab hf.continuousOn h

lemma local_step (P : ℝ[X]) {x δ B : ℝ} (hd : 0 < δ) (hb : 0 < B)
    (hs : |P.eval x| < B*δ) :
    (∃ y, |x-y| ≤ δ ∧ P.eval y = 0) ∨
    (∃ y, |x-y| ≤ δ ∧ |P.derivative.eval y| < B) := by
  obtain ⟨l,hl,he⟩ := exists_hasDerivAt_eq_slope (fun x => P.eval x) (fun x => P.derivative.eval x)
    (show x-δ < x by linarith) P.continuous.continuousOn (fun y _ => P.hasDerivAt y)
  obtain ⟨u,hu,hf⟩ := exists_hasDerivAt_eq_slope (fun x => P.eval x) (fun x => P.derivative.eval x)
    (show x < x+δ by linarith) P.continuous.continuousOn (fun y _ => P.hasDerivAt y)
  rw [sub_sub_cancel] at he
  rw [add_sub_cancel_left] at hf
  have he' := (eq_div_iff hd.ne').mp he
  have hf' := (eq_div_iff hd.ne').mp hf
  obtain ⟨hl,hl'⟩ := hl
  obtain ⟨hu,hu'⟩ := hu
  rw [abs_lt] at hs
  by_cases hv : ∃ y, |x-y| ≤ δ ∧ |P.derivative.eval y| < B
  · exact .inr hv
  push Not at hv
  have hsame : (B ≤ P.derivative.eval l ∧ B ≤ P.derivative.eval u) ∨
      (P.derivative.eval l ≤ -B ∧ P.derivative.eval u ≤ -B) := by
    have hne : ¬ ((P.derivative.eval l ≤ 0 ∧ 0 ≤ P.derivative.eval u) ∨
        (P.derivative.eval u ≤ 0 ∧ 0 ≤ P.derivative.eval l)) := by
      intro h
      obtain ⟨y,⟨hy,hy'⟩,hz⟩ := crossing P.derivative.continuous (by linarith : l ≤ u) h
      have := hv y (by rw [abs_le]; constructor <;> linarith)
      rw [hz,abs_zero] at this
      linarith
    have h₁ := hv l (by rw [abs_le]; constructor <;> linarith)
    have h₂ := hv u (by rw [abs_le]; constructor <;> linarith)
    rcases le_abs.mp h₁ with a|a <;> rcases le_abs.mp h₂ with b|b
    · exact .inl ⟨a,b⟩
    · exact (hne (.inr ⟨by linarith,by linarith⟩)).elim
    · exact (hne (.inl ⟨by linarith,by linarith⟩)).elim
    exact .inr ⟨by linarith,by linarith⟩
  left
  have hx : (P.eval (x-δ) ≤ 0 ∧ 0 ≤ P.eval (x+δ)) ∨
      (P.eval (x+δ) ≤ 0 ∧ 0 ≤ P.eval (x-δ)) := by
    rcases hsame with ⟨a,b⟩|⟨a,b⟩
    · left
      constructor <;> linarith [mul_le_mul_of_nonneg_right a hd.le,mul_le_mul_of_nonneg_right b hd.le]
    right
    constructor <;> linarith [mul_le_mul_of_nonneg_right a hd.le,mul_le_mul_of_nonneg_right b hd.le]
  obtain ⟨y,⟨hy,hy'⟩,hz⟩ := crossing P.continuous (by linarith : x-δ ≤ x+δ) hx
  exact ⟨y,by rw [abs_le]; constructor <;> linarith,hz⟩

lemma deriv_height {P : ℤ[X]} {H : ℝ} {d : ℕ} (hh : heightAtMost P H)
    (hd : P.natDegree ≤ d) : heightAtMost P.derivative (H*d) := by
  intro i
  rw [coeff_derivative,Int.cast_mul,abs_mul]
  push_cast
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ i+1)]
  by_cases h : i+1 ≤ d
  · exact mul_le_mul (hh _) (by exact_mod_cast h) (by positivity) ((abs_nonneg _).trans (hh 0))
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i+1)]
  simp only [Int.cast_zero,abs_zero,zero_mul]
  exact mul_nonneg ((abs_nonneg _).trans (hh 0)) (by positivity)

lemma toEval (P : ℤ[X]) (x : ℝ) : aeval x P = (P.map (algebraMap ℤ ℝ)).eval x := by
  rw [eval_map,aeval_def]

lemma nearby_root {x δ H : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) (d : ℕ)
    {P : ℤ[X]} (hp : P ≠ 0) (hd : P.natDegree ≤ d) (hh : heightAtMost P H)
    (hs : |aeval x P| < δ^d) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ d ∧ heightAtMost Q (H*d.factorial) ∧
      ∃ y : ℝ, |x-y| ≤ d*δ ∧ aeval y Q = 0 := by
  induction d generalizing x P H with
  | zero =>
    have hc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    have hn : P.coeff 0 ≠ 0 := fun he => hp (hc.trans (by rw [he,map_zero]))
    rw [hc,aeval_C,pow_zero] at hs
    have hv : (1:ℝ) ≤ |(P.coeff 0:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    exact (hv.not_gt hs).elim
  | succ d ih =>
    by_cases hz : P.natDegree = 0
    · have hc := eq_C_of_natDegree_eq_zero hz
      have hn : P.coeff 0 ≠ 0 := fun he => hp (hc.trans (by rw [he,map_zero]))
      rw [hc,aeval_C] at hs
      have hv : (1:ℝ) ≤ |(P.coeff 0:ℝ)| := by exact_mod_cast Int.one_le_abs hn
      exact (hv.not_gt (hs.trans_le (pow_le_one₀ hδ.le hu))).elim
    rw [pow_succ,toEval] at hs
    rcases local_step _ hδ (pow_pos hδ _) hs with ⟨y,hy,he⟩|⟨y,hy,he⟩
    · refine ⟨P,hp,hd,fun i => (hh i).trans (le_mul_of_one_le_right
        ((abs_nonneg _).trans (hh i)) (by exact_mod_cast Nat.factorial_pos _)),y,?_,?_⟩
      · exact hy.trans (le_mul_of_one_le_left hδ.le (by exact_mod_cast Nat.succ_pos d))
      rwa [toEval]
    rw [derivative_map,← toEval] at he
    have hne : derivative P ≠ 0 := by
      intro h
      exact hz (derivative_eq_zero.mp h)
    have hdeg : (derivative P).natDegree ≤ d := (natDegree_derivative_le P).trans (by omega)
    obtain ⟨Q,hQ,hQd,hQh,z,hz',h₀⟩ := ih hne hdeg (deriv_height hh hd) he
    refine ⟨Q,hQ,by omega,?_,z,?_,h₀⟩
    · rwa [Nat.factorial_succ,Nat.cast_mul,← mul_assoc]
    exact (abs_sub_le x y z).trans ((add_le_add hy hz').trans (by push_cast; linarith))


lemma root_house {P : ℤ[X]} {H : ℝ} (hp : P ≠ 0) (hh : heightAtMost P H)
    {K : Type} [Field K] [NumberField K] (z : K) (hz : aeval z P = 0) :
    house z ≤ H+1 := by
  let Q := P.map (algebraMap ℤ ℂ)
  have hinj : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  have hq : Q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp
  have hi : 1 ≤ ‖Q.leadingCoeff‖₊ := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_one,coe_nnnorm]
    unfold Q
    rw [leadingCoeff_map_of_injective hinj]
    change 1 ≤ ‖(P.leadingCoeff:ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hp)
  have hH := (abs_nonneg _).trans (hh 0)
  let R : NNReal := ⟨H,hH⟩
  have hsup : (Finset.range Q.natDegree).sup (fun i => ‖Q.coeff i‖₊) ≤ R := by
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    dsimp only [Q,R]
    rw [coe_nnnorm,coeff_map]
    change ‖(P.coeff i:ℂ)‖ ≤ H
    rw [Complex.norm_intCast]
    exact hh i
  have hc : Q.cauchyBound ≤ R+1 :=
    add_le_add_left ((div_le_self (by positivity) hi).trans hsup) _
  rw [house_eq_sup']
  change (_:ℝ) ≤ ((R+1:NNReal):ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup'_le
  intro σ _
  have he : Q.IsRoot (σ z) := by
    rw [IsRoot.def,eval_map]
    rw [aeval_def] at hz
    have hs := congrArg σ hz
    rw [hom_eval₂,map_zero] at hs
    have eq : σ.comp (algebraMap ℤ K) = algebraMap ℤ ℂ := Subsingleton.elim _ _
    rwa [eq] at hs
  exact (he.norm_lt_cauchyBound hq).le.trans hc

lemma small_of_root {P : ℤ[X]} {H y : ℝ} {d : ℕ} (hp : P ≠ 0)
    (hd : P.natDegree ≤ d) (hh : heightAtMost P H) (he : aeval y P = 0) :
    Small d (H+1) y := by
  let Q := P.map (algebraMap ℤ ℚ)
  have hq : Q ≠ 0 := (Polynomial.map_ne_zero_iff (show Function.Injective
    (algebraMap ℤ ℚ) from Int.cast_injective)).mpr hp
  have hQ : aeval y Q = 0 := by rwa [show Q = P.map (algebraMap ℤ ℚ) from rfl,aeval_map_algebraMap]
  have hi := (show IsAlgebraic ℚ y from ⟨Q,hq,hQ⟩).isIntegral
  let K := ℚ⟮y⟯
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hi
  let : NumberField K := NumberField.of_module_finite ℚ K
  let z : K := ⟨y,mem_adjoin_simple_self _ _⟩
  have hz : aeval z P = 0 := by
    apply K.val.injective
    rw [map_zero]
    rw [aeval_def]
    change K.val.toRingHom _ = 0
    rw [hom_eval₂,show K.val.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ ℝ from
      Subsingleton.elim _ _]
    exact he
  have hb : Module.finrank ℚ K ≤ d := by
    rw [IntermediateField.adjoin.finrank hi]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ y hQ) hq).trans (natDegree_map_le.trans hd)
  refine ⟨K,_,_,K.val.toRingHom,z,P.leadingCoeff.natAbs,rfl,hb,
    Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp),?_,?_,root_house hp hh z hz⟩
  · rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact (hh P.natDegree).trans (by linarith)
  have hu := isIntegral_leadingCoeff_smul P z hz
  rw [zsmul_eq_mul] at hu
  rw [← Int.cast_natCast,Int.natCast_natAbs]
  rcases le_total 0 P.leadingCoeff with h|h
  · rwa [abs_of_nonneg h]
  rw [abs_of_nonpos h,Int.cast_neg,neg_mul]
  exact hu.neg

variable {a : ℕ → ℕ}

lemma value_of_separation {x : ℝ} {E C d : ℕ} (hx : 2 ≤ x)
    (hE : ∀ y, Small d (x^(C+d.factorial+1)) y → 1 < |x-y| * x^E)
    (P : ℤ[X]) (hne : P ≠ 0) (hd : P.natDegree ≤ d) (hh : heightAtMost P (x^C)) :
    1 < |aeval x P| * x^((E+d)*d+1) := by
  have h₀ : 0 < x := by linarith
  have h₁ : 1 ≤ x := by linarith
  have huge (j : ℕ) : (j:ℝ) ≤ x^j :=
    (show (j:ℝ) ≤ 2^j by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le).trans
      (pow_le_pow_left₀ (by norm_num) hx j)
  let δ := (x^(E+d))⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h₁)
  have hlo : δ^d ≤ |aeval x P| := by
    by_contra! bad
    obtain ⟨Q,hQ,hd',hh',y,hy,he⟩ := nearby_root hδ hu d hne hd hh bad
    have hH : x^C*d.factorial+1 ≤ x^(C+d.factorial+1) := by
      have hb := mul_le_mul_of_nonneg_left (huge d.factorial) (pow_nonneg h₀.le C)
      rw [← pow_add] at hb
      rw [pow_succ]
      nlinarith [one_le_pow₀ h₁ (n := C+d.factorial)]
    have hs := small_of_root hQ hd' (fun i => (hh' i).trans (show x^C*d.factorial ≤
      x^(C+d.factorial+1)-1 by linarith)) he
    rw [sub_add_cancel] at hs
    apply (hE y hs).not_ge
    calc
      _ ≤ (x^d*δ)*x^E := mul_le_mul_of_nonneg_right
        (hy.trans (mul_le_mul_of_nonneg_right (huge d) hδ.le)) (pow_nonneg h₀.le _)
      _ = 1 := by unfold δ; rw [pow_add]; field_simp
  have hb : 1 ≤ |aeval x P| * x^((E+d)*d) := by
    rw [pow_mul]
    unfold δ at hlo
    rw [inv_pow] at hlo
    exact (inv_le_iff_one_le_mul₀ (by positivity : 0 < (x^(E+d))^d)).mp hlo
  rw [pow_succ,← mul_assoc]
  exact lt_of_lt_of_le (by linarith : 1 < x) (le_mul_of_one_le_left h₀.le hb)

/-- At every occurrence of a bounded symbol, even on unbounded words. -/
theorem polynomial_symbol (K C d : ℕ) :
    ∃ D : ℕ, ∀ a, Word a → ∀ t, Test a t → ∀ n : ℕ, a n ≤ K →
      ∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ d → heightAtMost P ((t^(2^n))^C) →
        1 < |aeval (t^(2^n)) P| * (t^(2^n))^D := by
  obtain ⟨E,hE⟩ := bounded_symbol K (C+d.factorial+1) d
  exact ⟨(E+d)*d+1,fun a ha t ht n hn =>
    value_of_separation (C := C) (size (test_data ha ht) n).2.1 (hE a ha t ht n hn)⟩

/-- An integer polynomial value bound. The degree and coefficient
exponent are arbitrary but fixed before observing the parameter or scale. -/
theorem polynomial_measure (ha : Word a) (hp : EventuallyPeriodic a) (C d : ℕ) :
    ∃ D : ℕ, ∀ t, Test a t → ∀ n : ℕ, ∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ d →
      heightAtMost P ((t^(2^n))^C) → 1 < |aeval (t^(2^n)) P| * (t^(2^n))^D := by
  obtain ⟨E,hE⟩ := algebraic_measure ha hp (C+d.factorial+1) d
  exact ⟨(E+d)*d+1,fun t ht n =>
    value_of_separation (C := C) (size (test_data ha ht) n).2.1 (hE t ht n)⟩

end
end OddGreedy.PowerTest.Windows

