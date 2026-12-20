import Spread

/-! # Integral rows and powers in a dyadic extension -/

namespace OddGreedy.PowerTest.Mahler
open Polynomial Filter Topology IntermediateField
noncomputable section

abbrev Box (N : ℕ) := Fin (N+1) × Fin (N+1)

variable {N : ℕ}

def row (c : Box N → ℤ) (j : Fin (N+1)) : ℤ[X] :=
  ∑ k : Fin (N+1), C (c (j,k)) * X ^ k.val

lemma row_nonzero {c : Box N → ℤ} (hc : ∃ l, c l ≠ 0) :
    ∃ j, row c j ≠ 0 := by
  obtain ⟨⟨j,k⟩,hn⟩ := hc
  refine ⟨j,fun h => hn ?_⟩
  have he := congrArg (fun P : ℤ[X] => P.coeff k.val) h
  simpa [row,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj] using he

local notation "L" => PadicAlgCl 2

lemma contract_two {x : L} (hx : ‖x-1‖ < 1) :
    Tendsto (fun n : ℕ => x^(2^n) - 1) atTop (𝓝 0) := by
  have h₂ : ‖(2:L)‖ < 1 := by
    have h := PadicAlgCl.norm_extends 2 (2:ℚ_[2])
    rw [map_ofNat] at h
    have ht := Padic.norm_p (p := 2)
    norm_num at ht
    linarith
  let r := max ‖x-1‖ ‖(2:L)‖
  have hr : r < 1 := max_lt hx h₂
  have hr' : 0 ≤ r := le_trans (norm_nonneg _) (le_max_left _ _)
  have hb (n : ℕ) : ‖x^(2^n)-1‖ ≤ r^(n+1) := by
    induction n with
    | zero => simpa only [pow_zero,pow_one,Nat.zero_add] using (le_max_left ‖x-1‖ ‖(2:L)‖)
    | succ n ih =>
      have hu : ‖x^(2^n)+1‖ ≤ r := by
        rw [show x^(2^n)+1 = x^(2^n)-1+2 by ring]
        refine (PadicAlgCl.isNonarchimedean 2 _ _).trans (max_le ?_ (le_max_right _ _))
        exact ih.trans (pow_le_of_le_one hr' hr.le (by omega))
      rw [pow_succ (2:ℕ),pow_mul,show (x^(2^n))^2-1 = (x^(2^n)-1)*(x^(2^n)+1) by ring,
        norm_mul,pow_succ r]
      exact mul_le_mul ih hu (norm_nonneg _) (by positivity)
  exact squeeze_zero_norm hb ((tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr' hr))

lemma near_one {x : L} (hx : ‖x‖ = 1) : ∃ m : ℕ, 0 < m ∧ ‖x^m-1‖ < 1 := by
  let E := ℚ_[2]⟮x⟯
  let y : E := ⟨x,mem_adjoin_simple_self _ _⟩
  let : FiniteDimensional ℚ_[2] E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  let : ProperSpace E := FiniteDimensional.proper ℚ_[2] E
  have hy : ‖y‖ = 1 := hx
  have hh (n : ℕ) : y^n ∈ Metric.closedBall (0:E) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_pow,hy,one_pow]
  obtain ⟨_,_,f,hf,hs⟩ := (isCompact_closedBall _ _).tendsto_subseq hh
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hs.cauchySeq 1 one_pos
  have hlt : f N < f (N+1) := hf (Nat.lt_succ_self N)
  refine ⟨f (N+1)-f N, by omega,?_⟩
  have hu := hN (N+1) (by omega) N le_rfl
  simp only [Function.comp_apply,dist_eq_norm] at hu
  have he : ‖y^(f (N+1)-f N)-1‖ < 1 := by
    rw [← one_mul ‖_‖, ← one_pow (f N), ← hy, ← norm_pow, ← norm_mul,mul_sub,mul_one,
      pow_mul_pow_sub y hlt.le,norm_pow,hy,one_pow]
    exact hu
  exact he

end
end OddGreedy.PowerTest.Mahler
