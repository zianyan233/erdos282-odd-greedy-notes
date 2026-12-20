import Auxiliary

/-!
# Curves through a pair of transcendental elements

The coefficient field is arbitrary. We use the two polynomial degrees
separately. An irreducible equation divides every equation of the pair.
The degree bound for the exceptional output fibers comes directly from
the Sylvester matrix.
-/

namespace OddGreedy.PowerTest.Curves
open Polynomial Polynomial.Bivariate
noncomputable section
set_option maxHeartbeats 800000

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {x z : L} {A B : K[X][Y]} {N : ℕ}

lemma irred_factor (hA : A ≠ 0) (he : aevalAeval x z A = 0) :
    ∃ B, Irreducible B ∧ B ∣ A ∧ aevalAeval x z B = 0 := by
  induction A using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hA rfl).elim
  | unit u hu => exact ((hu.map (aevalAeval x z)).ne_zero he).elim
  | mul a i ha hi ih =>
    rw [map_mul,mul_eq_zero] at he
    rcases he with h|h
    · exact ⟨i,hi,dvd_mul_right _ _,h⟩
    obtain ⟨b,hb,hd,hv⟩ := ih ha h
    exact ⟨b,hb,dvd_mul_of_dvd_right hd _,hv⟩

lemma positive (hx : Transcendental K x) (hA : A ≠ 0) (he : aevalAeval x z A = 0) :
    0 < A.natDegree := by
  by_contra! hn
  obtain ⟨p,rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
  rw [aevalAeval_C] at he
  have hp := (transcendental_iff_injective.mp hx) (he.trans (map_zero _).symm)
  exact hA (by rw [hp,map_zero])

lemma primitive (hi : Irreducible A) (hp : 0 < A.natDegree) : A.IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  rintro c ⟨q,hq⟩
  rcases hi.isUnit_or_isUnit hq with h|h
  · exact isUnit_C.mp h
  rw [hq] at hp
  have := natDegree_mul_le (p := C c) (q := q)
  rw [natDegree_C,natDegree_eq_zero_of_isUnit h] at this
  omega

lemma nonzero (hi : Irreducible A) (hp : 0 < A.natDegree) (hd : ¬ A ∣ B) :
    resultant A B ≠ 0 := by
  let F := FractionRing K[X]
  let f := algebraMap K[X] F
  have hj : Function.Injective f := IsFractionRing.injective _ _
  have ht : Irreducible (A.map f) :=
    ((primitive hi hp).irreducible_iff_irreducible_map_fraction_map (K := F)).mp hi
  have hc : IsCoprime (A.map f) (B.map f) :=
    ht.coprime_iff_not_dvd.mpr fun hh =>
      hd ((primitive hi hp).dvd_of_fraction_map_dvd_fraction_map (K := F) hh)
  have hn := resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective hj,natDegree_map_eq_of_injective hj,resultant_map_map] at hn
  exact fun h => hn (by rw [h,map_zero])

lemma common (hp : 0 < A.natDegree) (ha : aevalAeval x z A = 0)
    (hb : aevalAeval x z B = 0) : aeval x (resultant A B) = 0 := by
  obtain ⟨p,q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant A B le_rfl le_rfl (Or.inl hp.ne')
  rw [← aevalAeval_C x z,← he,map_add,map_mul,map_mul,ha,hb,zero_mul,zero_mul,add_zero]

lemma divides (hx : Transcendental K x) (hi : Irreducible A) (ha : aevalAeval x z A = 0)
    (hb : aevalAeval x z B = 0) : A ∣ B := by
  have hp := positive hx hi.ne_zero ha
  by_contra hd
  exact nonzero hi hp hd ((transcendental_iff_injective.mp hx)
    ((common hp ha hb).trans (map_zero _).symm))

lemma swap_coeff (A : K[X][Y]) (i j : ℕ) : ((swap A).coeff i).coeff j = (A.coeff j).coeff i := by
  induction A using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => simp only [map_add,coeff_add,h₁,h₂]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add _ _ h₁ h₂ => simp only [map_add,coeff_add] at *; rw [h₁,h₂]
    | monomial k c =>
      rw [swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

lemma coeff_degree (A : K[X][Y]) (i : ℕ) : (A.coeff i).natDegree ≤ (swap A).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← swap_coeff,coeff_eq_zero_of_natDegree_lt hj,coeff_zero]

lemma det_bound {s : ℕ} (M : Matrix (Fin s) (Fin s) K[X])
    (h : ∀ i j, (M i j).natDegree ≤ N) : M.det.natDegree ≤ s*N := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h (σ i) i)

lemma res_degree (ha : ∀ i, (A.coeff i).natDegree ≤ N)
    (hb : ∀ i, (B.coeff i).natDegree ≤ N) :
    (resultant A B).natDegree ≤ (A.natDegree + B.natDegree)*N := by
  apply det_bound
  intro i j
  refine Fin.addCases (fun u => ?_) (fun v => ?_) j
  · rw [sylvester,Matrix.of_apply,Fin.addCases_left]
    split
    · exact hb _
    simp
  · rw [sylvester,Matrix.of_apply,Fin.addCases_right]
    split
    · exact ha _
    simp

lemma output_degree (h₁ : (swap A).natDegree ≤ N) (h₂ : A.natDegree ≤ N) :
    (resultant A (derivative A)).natDegree ≤ (N+N)*N := by
  have h (i) := (coeff_degree A i).trans h₁
  have hd (i) : ((derivative A).coeff i).natDegree ≤ N := by
    rw [coeff_derivative,← Nat.cast_succ,← C_eq_natCast]
    exact natDegree_mul_le.trans (by rw [natDegree_C,add_zero]; exact h _)
  exact (res_degree h hd).trans (Nat.mul_le_mul_right _ (Nat.add_le_add h₂
    ((natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans h₂))))

/-- A box of coefficients, with the first index recording powers of Z. -/
def boxPoly (c : Fin (N+1) × Fin (N+1) → K) : K[X][Y] :=
  ∑ j, C (C (c j) * X^j.2.val) * Y^j.1.val

lemma box_coeff (c : Fin (N+1) × Fin (N+1) → K) (j : Fin (N+1) × Fin (N+1)) :
    ((boxPoly c).coeff j.1.val).coeff j.2.val = c j := by
  rw [boxPoly,finsetSum_coeff,finsetSum_coeff,Finset.sum_eq_single j]
  · rw [coeff_C_mul_X_pow,if_pos rfl,coeff_C_mul_X_pow,if_pos rfl]
  · intro k _ hk
    rw [coeff_C_mul_X_pow]
    split
    · rename_i h
      rw [coeff_C_mul_X_pow,if_neg]
      exact fun e => hk (Prod.ext (Fin.ext h.symm) (Fin.ext e.symm))
    exact coeff_zero _
  · simp

lemma box_bounds (c : Fin (N+1) × Fin (N+1) → K) :
    (boxPoly c).natDegree ≤ N ∧ (swap (boxPoly c)).natDegree ≤ N := by
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro j _
    exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow,zero_add]; exact Nat.le_of_lt_succ j.1.isLt)
  · rw [boxPoly,map_sum]
    apply natDegree_sum_le_of_forall_le
    intro j _
    rw [map_mul C,map_pow C,map_mul,map_mul,map_pow,map_pow,swap_C_C,swap_X,swap_Y,← C_pow]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,add_zero]
    exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow,zero_add]; exact Nat.le_of_lt_succ j.2.isLt)

lemma extract {c : Fin (N+1) × Fin (N+1) → K} (hc : ∃ j, c j ≠ 0)
    (h : ∑ j, algebraMap K L (c j) * (z ^ j.1.val * x ^ j.2.val) = 0) :
    ∃ A : K[X][Y], Irreducible A ∧ aevalAeval x z A = 0 ∧
      (swap A).natDegree ≤ N ∧ A.natDegree ≤ N := by
  obtain ⟨j,hj⟩ := hc
  have hn : boxPoly c ≠ 0 := by
    intro he
    apply hj
    rw [← box_coeff c j,he,coeff_zero,coeff_zero]
  have he : aevalAeval x z (boxPoly c) = 0 := by
    rw [boxPoly,map_sum,← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,aevalAeval_C,map_pow,aevalAeval_Y,map_mul,aeval_C,map_pow,aeval_X]
    ring
  obtain ⟨P,hP,hd,hv⟩ := irred_factor hn he
  exact ⟨P,hP,hv,(natDegree_le_of_dvd (map_dvd swap hd) (by simpa using hn)).trans (box_bounds c).2,
    (natDegree_le_of_dvd hd hn).trans (box_bounds c).1⟩

end
end OddGreedy.PowerTest.Curves
