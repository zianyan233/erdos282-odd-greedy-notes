import Mathlib

/-!
Reverse prediction for odd-greedy labels. The block polynomial takes a label to
the label q steps later given a word of nonzero gaps. After substituting the
later labels, each coefficient of a proposed reverse equation is a polynomial
in the label at time q. A nontrivial equation of degree less than 2^q must
have a large coefficient after substitution and clearing denominators.
-/

namespace OddInverseR2
open Polynomial

noncomputable def step (s t : ℚ) : ℚ[X] := C (1 / s) * X ^ 2 - X + C t

noncomputable def block (s : ℕ → ℚ) : ℕ → ℚ[X]
  | 0 => X
  | q+1 => (step (s q) (s (q+1))).comp (block s q)

theorem block_eval (d s : ℕ → ℚ)
    (h : ∀ i, d (i+1) = d i ^ 2 / s i - d i + s (i+1)) (q : ℕ) :
    (block s q).eval (d 0) = d q := by
  induction q with
  | zero => simp [block]
  | succ q ih =>
    rw [block, eval_comp, ih, h q]
    simp only [step, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    ring

theorem block_degree (s : ℕ → ℚ) (hs : ∀ i, s i ≠ 0) (q : ℕ) :
    (block s q).natDegree = 2 ^ q := by
  induction q with
  | zero => simp [block]
  | succ q ih =>
    have hd : (C (1 / s q) * (X : ℚ[X]) ^ 2).natDegree = 2 := by
      rw [natDegree_C_mul (by simp [hs]), natDegree_X_pow]
    have hd' : (C (1 / s q) * (X : ℚ[X]) ^ 2 - X).natDegree = 2 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hd, natDegree_X]; decide), hd]
    rw [block, natDegree_comp, ih, step,
      natDegree_add_eq_left_of_natDegree_lt (by rw [hd', natDegree_C]; decide), hd', pow_succ']

theorem small_coeffs (P : ℤ[X]) (d : ℤ) (hd : 0 < d)
    (he : P.eval d = 0) (hb : ∀ n, |P.coeff n| < d) : P = 0 := by
  ext n
  rw [coeff_zero]
  induction n generalizing P with
  | _ =>
    have hc : P.coeff 0 = 0 := by
      by_contra h
      have hdiv : d ∣ |P.coeff 0| :=
        (dvd_abs _ _).mpr (IsRoot.dvd_coeff_zero (show P.IsRoot d from he))
      exact (hb 0).not_ge (Int.le_of_dvd (abs_pos.mpr h) hdiv)
    first
    | exact hc
    | rename_i n ih
      rw [← coeff_divX]
      refine ih P.divX ?_ (fun j => by rw [coeff_divX]; exact hb _)
      have ht := congrArg (eval d) (divX_mul_X_add P)
      rw [eval_add, eval_mul, eval_X, eval_C, hc, he, add_zero] at ht
      exact (mul_eq_zero.mp ht).resolve_right hd.ne'

/-- Polynomials in a degree-N block, multiplied by X^i for i < N,
have pairwise disjoint leading degrees. -/
theorem reverse_free (B : ℚ[X]) (P : ℕ → ℚ[X]) (m : ℕ)
    (hm : m ≤ B.natDegree)
    (ht : ∃ i < m, (P i).comp B ≠ 0) :
    ∑ i ∈ Finset.range m, (P i).comp B * X ^ i ≠ 0 := by
  let F (i : ℕ) := (P i).comp B * X ^ i
  have residue (i : ℕ) (hi : i < m) (h : F i ≠ 0) :
      (F i).natDegree % B.natDegree = i := by
    have h' : (P i).comp B ≠ 0 := fun he => h (by simp [F, he])
    unfold F
    rw [natDegree_mul h' (by simp), natDegree_comp, natDegree_X_pow,
      Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hi.trans_le hm)]
  have hdeg : (∑ i ∈ Finset.range m, F i).degree =
      (Finset.range m).sup fun i => (F i).degree := by
    apply degree_sum_eq_of_disjoint
    intro i hi j hj hij
    change (F i).degree ≠ (F j).degree
    intro he
    apply hij
    rw [← residue i (Finset.mem_range.mp hi.1) hi.2,
      ← residue j (Finset.mem_range.mp hj.1) hj.2, natDegree_eq_of_degree_eq he]
  obtain ⟨i, hi, hn⟩ := ht
  have hfi : F i ≠ 0 := mul_ne_zero hn (by simp)
  have hb : (F i).degree ≤ (∑ j ∈ Finset.range m, F j).degree :=
    hdeg.symm ▸ Finset.le_sup (f := fun j => (F j).degree) (Finset.mem_range.mpr hi)
  change (∑ i ∈ Finset.range m, F i) ≠ 0
  intro hz
  rw [hz, degree_zero] at hb
  exact hfi (degree_eq_bot.mp (le_bot_iff.mp hb))

/-- A reverse equation of degree m-1 with small cleared coefficients
needs degree at least 2^q. Only one actual coefficient need be nonzero. -/
theorem reverse_degree (s : ℕ → ℚ) (hs : ∀ i, s i ≠ 0) (q : ℕ)
    (d : ℤ) (hd : 0 < d) (P : ℕ → ℚ[X]) (m : ℕ)
    (hn : ∃ i < m, (P i).eval ((block s q).eval (d : ℚ)) ≠ 0)
    (he : ∑ i ∈ Finset.range m, (P i).eval ((block s q).eval (d : ℚ)) * (d : ℚ) ^ i = 0)
    (c : ℚ) (hc : c ≠ 0) (Q : ℤ[X])
    (hQ : Q.map (Int.castRingHom ℚ) =
      C c * ∑ i ∈ Finset.range m, (P i).comp (block s q) * X ^ i)
    (hb : ∀ n, |Q.coeff n| < d) : 2 ^ q < m := by
  have hzero : Q.eval d = 0 := by
    have h := congrArg (eval (d : ℚ)) hQ
    change eval ((Int.castRingHom ℚ) d) (Q.map (Int.castRingHom ℚ)) = _ at h
    rw [eval_map_apply, eval_mul, eval_C, eval_finsetSum] at h
    simp only [eval_mul, eval_comp, eval_pow, eval_X, he, mul_zero] at h
    simp only [Int.coe_castRingHom] at h
    exact_mod_cast h
  have hz := small_coeffs Q d hd hzero hb
  rw [hz, Polynomial.map_zero] at hQ
  by_contra! hm
  obtain ⟨i, hi, hv⟩ := hn
  apply mul_ne_zero (C_ne_zero.mpr hc) (reverse_free (block s q) P m
    (by rw [block_degree s hs]; exact hm) ⟨i, hi, ?_⟩) hQ.symm
  intro h
  apply hv
  rw [← eval_comp, h, eval_zero]

#print axioms block_eval
#print axioms block_degree
#print axioms reverse_degree

end OddInverseR2
