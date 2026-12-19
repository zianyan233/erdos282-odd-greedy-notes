import SourceFourier
import Intersection

/-!
# Finite Fourier moments with a new digit

We expand an even Fourier moment over a finite cyclic group and apply
Hölder to the extra frequency variable. Different parents can use
different permutations of the list of absolute values.
-/

namespace OddGreedy.IntersectionMoment

open Finset
open scoped ComplexConjugate

noncomputable section

variable {ι τ : Type*} [Fintype ι] [Fintype τ] {q r : ℕ} [NeZero q]

def transform (x : ι → ZMod q) (w : ι → ℂ) (j : ZMod q) : ℂ :=
  ∑ i, ZMod.stdAddChar (j * x i) * w i

def delta (x : ι → ZMod q) (a : Fin r → ι × ι) : ZMod q :=
  ∑ i, (x (a i).1 - x (a i).2)

def mass (w : ι → ℂ) (a : Fin r → ι × ι) : ℂ :=
  ∏ i, w (a i).1 * conj (w (a i).2)

def mult (x : ι → ZMod q) (a : Fin r → ι × ι) : ℕ :=
  if delta x a = 0 then q else 0

lemma char_prod {α : Type*} (f : α → ZMod q) (s : Finset α) :
    ∏ i ∈ s, ZMod.stdAddChar (f i) = ZMod.stdAddChar (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert x s hx ih => rw [prod_insert hx, sum_insert hx, AddChar.map_add_eq_mul, ih]

lemma square (x : ι → ZMod q) (w : ι → ℂ) (j : ZMod q) :
    ((‖transform x w j‖ : ℝ) : ℂ)^2 =
      ∑ p : ι × ι, ZMod.stdAddChar (j * (x p.1 - x p.2)) * (w p.1 * conj (w p.2)) := by
  rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj, transform, map_sum, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
  dsimp
  rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj, mul_sub, sub_eq_add_neg,
    AddChar.map_add_eq_mul]
  ring

lemma expansion (x : ι → ZMod q) (w : ι → ℂ) (r : ℕ) :
    ((∑ j, ‖transform x w j‖^(2*r) : ℝ) : ℂ) =
      ∑ a : Fin r → ι × ι, (mult x a : ℂ) * mass w a := by
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, pow_mul, square, Fintype.sum_pow]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [prod_mul_distrib, char_prod, ← mul_sum, ← sum_mul]
  have ho : (∑ j, ZMod.stdAddChar (j * delta x a)) = (mult x a : ℂ) := by
    by_cases he : delta x a = 0 <;>
      simp [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card, mult, he]
  unfold delta at ho
  rw [ho]
  simp only [mass, prod_mul_distrib]

omit [Fintype ι] in
lemma mass_bound (hr : 0 < r) (X : τ → ℝ) (hx : ∀ z, 0 ≤ X z)
    (e : ι → Equiv.Perm τ) (w : τ → ι → ℂ)
    (hw : ∀ z i, ‖w z i‖ = X (e i z)) (a : Fin r → ι × ι) :
    ‖∑ z, mass (w z) a‖ ≤ ∑ z, X z ^ (2*r) := by
  let E : Fin r ⊕ Fin r → Equiv.Perm τ :=
    Sum.elim (fun i => e (a i).1) (fun i => e (a i).2)
  have he : (univ : Finset (Fin r ⊕ Fin r)).Nonempty :=
    ⟨Sum.inl ⟨0,hr⟩, mem_univ _⟩
  have hh := Fourier.digit_holder univ he X hx E
  simp only [card_univ, Fintype.card_sum, Fintype.card_fin, ← two_mul] at hh
  refine (norm_sum_le _ _).trans ((le_of_eq ?_).trans hh)
  refine sum_congr rfl fun z _ => ?_
  simp [mass, norm_prod, hw, prod_mul_distrib, Fintype.prod_sum_type, E]

set_option maxHeartbeats 600000 in
/-- Frequency splitting for one extra digit. The weights at each parent
have the same list of magnitudes as the extra frequency ranges over τ. -/
theorem moment_step (hr : 0 < r) (x : ι → ZMod q)
    (X : τ → ℝ) (hx : ∀ z, 0 ≤ X z) (e : ι → Equiv.Perm τ) (w : τ → ι → ℂ)
    (hw : ∀ z i, ‖w z i‖ = X (e i z)) :
    ∑ z, ∑ j, ‖transform x (w z) j‖^(2*r) ≤
      (∑ j, ‖transform x (fun _ => 1) j‖^(2*r)) * ∑ z, X z ^ (2*r) := by
  have hone : ∑ j, ‖transform x (fun _ => 1) j‖^(2*r) =
      ∑ a : Fin r → ι × ι, (mult x a : ℝ) := by
    apply Complex.ofReal_injective
    rw [expansion]
    simp [mass]
  have hnonneg : 0 ≤ ∑ z, ∑ j, ‖transform x (w z) j‖^(2*r) :=
    sum_nonneg fun z _ => sum_nonneg fun j _ => pow_nonneg (norm_nonneg _) _
  rw [hone, sum_mul, ← Complex.norm_of_nonneg hnonneg, Complex.ofReal_sum]
  simp only [expansion]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [← mul_sum, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (mass_bound hr X hx e w hw a) (by positivity)

variable {p : ℕ} [NeZero p]

def freq (z : ZMod p) (j : ZMod q) : ZMod (p*q) := ↑(z.val+p*j.val)

lemma freq_val (z : ZMod p) (j : ZMod q) : (freq z j).val = z.val+p*j.val := by
  apply ZMod.val_natCast_of_lt
  have hj := Nat.mul_le_mul_left p (show j.val+1 ≤ q from j.val_lt)
  rw [Nat.mul_add, mul_one] at hj
  have hz := z.val_lt
  omega

def frequency : ZMod p × ZMod q ≃ ZMod (p*q) :=
  Equiv.ofBijective (fun a => freq a.1 a.2) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Fintype.card_prod, ZMod.card]⟩
    rintro ⟨z,j⟩ ⟨z',j'⟩ he
    have h := congrArg ZMod.val he
    change (freq z j).val = (freq z' j').val at h
    rw [freq_val, freq_val] at h
    have h₀ := congrArg (· % p) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt z.val_lt,
      Nat.mod_eq_of_lt z'.val_lt] at h₀
    have h₁ : z = z' := ZMod.val_injective p h₀
    subst z'
    exact Prod.ext rfl (ZMod.val_injective q
      (Nat.eq_of_mul_eq_mul_left (NeZero.pos p) (Nat.add_left_cancel h))))

def E (q : ℕ) [NeZero q] (a : ℤ) : ℂ := ZMod.stdAddChar (a : ZMod q)

lemma E_scale_left (p q : ℕ) [NeZero p] [NeZero q] (a : ℤ) :
    E (p*q) (p*a) = E q a := by
  rw [E, E, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  field_simp

lemma E_scale_right (p q : ℕ) [NeZero p] [NeZero q] (a : ℤ) :
    E (p*q) (q*a) = E p a := by
  rw [E, E, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  field_simp

lemma E_add (a b : ℤ) : E q (a+b) = E q a * E q b := by
  simp only [E, Int.cast_add, AddChar.map_add_eq_mul]

lemma split_char (z : ZMod p) (j : ZMod q) (x : ℤ) :
    ZMod.stdAddChar (freq z j * (x : ZMod (p*q))) =
      ZMod.stdAddChar (j * (x : ZMod q)) * E (p*q) (z.val*x) := by
  have h : ZMod.stdAddChar (freq z j * (x : ZMod (p*q))) =
      E (p*q) ((z.val + (p:ℤ)*j.val) * x) := by simp [freq, E]
  rw [h, add_mul, mul_assoc, E_add, E_scale_left, mul_comm]
  simp [E]

lemma lift_char (z : ZMod p) (j : ZMod q) (x d : ℤ) :
    ZMod.stdAddChar (freq z j * ((x + (q:ℤ)*d : ℤ) : ZMod (p*q))) =
      ZMod.stdAddChar (freq z j * (x : ZMod (p*q))) * ZMod.stdAddChar (z * (d : ZMod p)) := by
  rw [Int.cast_add, mul_add, AddChar.map_add_eq_mul]
  congr 1
  have h := E_scale_right p q (((z.val:ℤ) + (p:ℤ)*j.val)*d)
  rw [show (q:ℤ)*((z.val + (p:ℤ)*j.val)*d) =
    ((z.val:ℤ)+(p:ℤ)*j.val)*(q*d) by ring] at h
  simpa [E, freq, ZMod.natCast_zmod_val, ZMod.natCast_self] using h

def branches (q : ℕ) (x d : ι → ℤ) (ib : ι × Bool) : ℤ :=
  if ib.2 then x ib.1 + (q:ℤ) * d ib.1 else x ib.1

def digitWeight (q : ℕ) [NeZero q] (x d : ι → ℤ) (z : ZMod p) (i : ι) : ℂ :=
  E (p*q) (z.val * x i) * (1 + ZMod.stdAddChar (z * (d i : ZMod p)))

lemma branch_eq (x d : ι → ℤ) (z : ZMod p) (j : ZMod q) :
    transform (fun b => (branches q x d b : ZMod (p*q))) (fun _ => 1) (freq z j) =
      transform (fun i => (x i : ZMod q)) (digitWeight q x d z) j := by
  rw [transform, transform, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool, branches, if_true, Bool.false_eq_true, if_false, mul_one]
  rw [lift_char, split_char, digitWeight]
  ring

def digitMoment (p : ℕ) [NeZero p] (r : ℕ) : ℝ :=
  ∑ z : ZMod p, ‖(1:ℂ) + ZMod.stdAddChar z‖^(2*r)

def rawMoment (q : ℕ) [NeZero q] (x : ι → ℤ) (r : ℕ) : ℝ :=
  ∑ j : ZMod q, ‖transform (fun i => (x i : ZMod q)) (fun _ => 1) j‖^(2*r)

theorem binary_step [Fact p.Prime] (q : ℕ) [NeZero q] (hr : 0 < r)
    (x d : ι → ℤ) (hd : ∀ i, (d i : ZMod p) ≠ 0) :
    rawMoment (p*q) (branches q x d) r ≤ rawMoment q x r * digitMoment p r := by
  have he := moment_step hr (fun i => (x i : ZMod q))
    (fun z : ZMod p => ‖(1:ℂ)+ZMod.stdAddChar z‖)
    (fun _ => norm_nonneg _) (fun i => Equiv.mulRight₀ _ (hd i))
    (digitWeight q x d) (by
      intro z i
      rw [digitWeight, norm_mul, E, AddChar.norm_apply, one_mul]
      rfl)
  refine le_trans (le_of_eq ?_) he
  unfold rawMoment
  rw [← Equiv.sum_comp (frequency (p := p) (q := q)), Fintype.sum_prod_type]
  exact sum_congr rfl fun z _ => sum_congr rfl fun j _ => by
    dsimp [frequency]
    rw [branch_eq]

/-- A binary tree of residues written with arbitrary integer representatives.
The two children at level m differ by p^m times a unit modulo p. -/
inductive Tree (p : ℕ) : ℕ → (ι : Type) → [Fintype ι] → (ι → ℤ) → Prop
  | root (x : Unit → ℤ) : Tree p 0 Unit x
  | grow {m : ℕ} {α : Type} [Fintype α] {x : α → ℤ} (d : α → ℤ)
      (h : Tree p m α x) (hd : ∀ i, (d i : ZMod p) ≠ 0) :
      Tree p (m+1) (α × Bool) (branches (p^m) x d)

theorem raw_bound [Fact p.Prime] {m : ℕ} {α : Type} [Fintype α] {x : α → ℤ}
    (h : Tree p m α x) (hr : 0 < r) :
    rawMoment (p^m) x r ≤ digitMoment p r ^ m := by
  induction h with
  | root x =>
    have hn (z : ZMod (p^0)) : ‖ZMod.stdAddChar z‖ = 1 := AddChar.norm_apply _ _
    simp only [rawMoment, transform, Fintype.sum_unique, mul_one, hn, one_pow,
      sum_const, card_univ, ZMod.card, pow_zero, one_smul, le_refl]
  | @grow m α _ x d _ hd ih =>
    have aux := (binary_step (p^m) hr x d hd).trans
      (mul_le_mul_of_nonneg_right ih (show 0 ≤ digitMoment p r from
        sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _))
    simpa only [pow_succ' p, pow_succ (digitMoment p r)] using aux

/-- The normalized digit moment estimate in equation (7). -/
theorem binary_moment [Fact p.Prime] {m : ℕ} {α : Type} [Fintype α] {x : α → ℤ}
    (h : Tree p m α x) (hr : 0 < r) :
    ∑ j : ZMod (p^m),
      (‖transform (fun i => (x i : ZMod (p^m))) (fun _ => 1) j‖ / (2:ℝ)^m)^(2*r)
      ≤ (digitMoment p r / (2:ℝ)^(2*r))^m := by
  simp only [div_pow, ← sum_div, ← pow_mul]
  rw [Nat.mul_comm m (2*r)]
  exact div_le_div_of_nonneg_right (raw_bound h hr) (by positivity)

def binomialMass (p r : ℕ) : ℕ :=
  ∑ k ∈ range (2*r+1), (if (k:ZMod p) - r = 0 then p else 0) * (2*r).choose k

lemma char_norm_pow (z : ZMod p) (r : ℕ) :
    ((‖(1:ℂ) + ZMod.stdAddChar z‖^(2*r) : ℝ) : ℂ) =
    ∑ k ∈ range (2*r+1),
      ZMod.stdAddChar (z * ((k:ZMod p)-(r:ZMod p))) * ((2*r).choose k : ℂ) := by
  let χ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have hbase : ((‖(1:ℂ) + χ z‖^2 : ℝ) : ℂ) = χ (-z) * (χ z + 1)^2 := by
    rw [Complex.sq_norm, ← Complex.mul_conj, map_add, map_one, ← χ.map_neg_eq_conj]
    have hmul : χ (-z) * χ z = 1 := by
      rw [← χ.map_add_eq_mul, neg_add_cancel, χ.map_zero_eq_one]
    linear_combination -(χ z + 1) * hmul
  rw [pow_mul, Complex.ofReal_pow, hbase, mul_pow, ← pow_mul, add_pow, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, ← mul_assoc, ← χ.map_nsmul_eq_pow, ← χ.map_nsmul_eq_pow,
    ← χ.map_add_eq_mul]
  have he : r • (-z) + k • z = z * ((k:ZMod p)-(r:ZMod p)) := by
    rw [nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [he]

theorem digit_exact (p : ℕ) [NeZero p] (r : ℕ) :
    digitMoment p r = binomialMass p r := by
  apply Complex.ofReal_injective
  simp only [digitMoment, Complex.ofReal_sum, char_norm_pow]
  rw [Complex.ofReal_natCast]
  rw [sum_comm]
  simp only [← sum_mul, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card,
    binomialMass, Nat.cast_sum, Nat.cast_mul]

set_option maxHeartbeats 800000 in
theorem digit_13 : digitMoment 13 33 = 94909760103907760700 := by
  rw [digit_exact]
  have hexact : binomialMass 13 33 = 94909760103907760700 := by
    let f (k : ℕ) := (if (k : ZMod 13) - (33:ZMod 13) = 0 then 13 else 0) *
      (Nat.factorial 66 / (Nat.factorial k * Nat.factorial (66-k)))
    have he : (∑ k ∈ range 67, f k) = (94909760103907760700 : ℕ) := by
      unfold f
      decide +kernel
    refine Eq.trans ?_ he
    unfold binomialMass
    refine sum_congr rfl fun k hk => ?_
    rw [Nat.choose_eq_factorial_div_factorial (show k ≤ 2*33 by
      have := mem_range.mp hk
      omega)]
    simp only [f, Nat.cast_ofNat, show 2*33 = 66 by decide]
  rw [hexact]
  norm_num

lemma fiber_norm (p q : ℕ) [NeZero p] [NeZero q] (a b : ℤ) (x : ι → ℤ) (m : ℕ) :
    ‖(∑ i, E (p*q) (a+(p:ℤ)*(b*x i))) / (2:ℂ)^m‖ =
      ‖transform (fun i => (x i : ZMod q)) (fun _ => 1) (b : ZMod q)‖ / (2:ℝ)^m := by
  simp only [E_add, E_scale_left, ← mul_sum, norm_div, norm_mul, norm_pow, show ‖(2:ℂ)‖ = 2 by norm_num]
  simp [transform, E, Int.cast_mul, AddChar.norm_apply]

open OddGreedy.Intersection

/-- Finite exponential cancellation for three balanced blocks as in (5),
at p = 13. The inputs are the constant terms, integer slopes, middle nodes
and conditional binary trees. No hypothesis on any Fourier sum is needed.
The word and branch data remain explicit hypotheses. -/
theorem block_decay13 {m : ℕ} {α : Type} [Fintype α]
    (a c : ℕ → ℕ → ℤ) (y : ℕ → ℤ) (x : ℕ → α → ℤ)
    (hy : Separated 13 m y) (hc : HasReflection 13 m y c)
    (hx : ∀ v ∈ range (2^m), Tree 13 m α (x v)) :
    (‖∑ u ∈ range (2^m), ∑ v ∈ range (2^m), ∑ i,
      E (13^(2*m) * 13^m) (a u v + ((13^(2*m):ℕ):ℤ) * (c u v * x v i))‖ /
      (2:ℝ)^(3*m))^66 ≤
      4*((m:ℝ)+1) * (94909760103907760700 / 147573952589676412928 : ℝ)^m := by
  let z (u v : ℕ) : ℂ := (∑ i, E (13^(2*m) * 13^m)
    (a u v + ((13^(2*m):ℕ):ℤ) * (c u v * x v i))) / (2:ℂ)^m
  let f (v : ℕ) (t : ZMod (13^m)) : ℝ :=
    ‖transform (fun i => (x v i : ZMod (13^m))) (fun _ => 1) t‖ / (2:ℝ)^m
  let M := digitMoment 13 33 / (2:ℝ)^(2*33)
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h := Fourier.balanced (m := m) (r := 33) (M := M)
    (fun u v => (c u v : ZMod (13^m))) z f
    (fun u _ v _ => le_of_eq (fiber_norm _ _ _ _ _ _))
    (collision13 hy hc) (fun v hv => binary_moment (hx v hv) (by decide))
  have hM : M / 2 = (94909760103907760700 / 147573952589676412928 : ℝ) := by
    unfold M
    rw [digit_13]
    norm_num
  rw [hM] at h
  unfold z at h
  simp only [← sum_div, norm_div, norm_pow, show ‖(2:ℂ)‖ = 2 by norm_num, div_div, ← pow_add (2:ℝ),
    show m + 2*m = 3*m by omega] at h
  exact h

#print axioms moment_step
#print axioms binary_step
#print axioms binary_moment
#print axioms digit_13
#print axioms block_decay13

end
end OddGreedy.IntersectionMoment
