import Discrepancy

/-!
# Algebraic coefficients in the simultaneous wave test

The derivatives here are in the original parameter, at every positive
return depth. The rational jet is evaluated at the integer witness.
The coefficients of the three differences can be arbitrary real
algebraic numbers, with at least one nonzero.
-/
namespace OddGreedy.PowerTest.Jets
open Polynomial Box42
noncomputable section
set_option maxHeartbeats 2000000

abbrev Alg := ↥(algebraicClosure ℚ ℝ)
def embed := algebraMap Alg ℝ

def consecutiveTerms (m : ℕ) (a b c d : Alg) : Alg[X] :=
  C a * X^(m+3) + C b * X^(m+2) + C c * X^(m+1) + C d

lemma nonconstant (m : ℕ) {a b c : Alg} (d : Alg) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (consecutiveTerms m a b c d).natDegree ≠ 0 := by
  intro he
  have hl (k : ℕ) : (consecutiveTerms m a b c d).coeff (m+k+1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rcases h with h|h|h
  · apply h
    simpa [consecutiveTerms,coeff_C_mul_X_pow,coeff_C] using hl 2
  · apply h
    simpa [consecutiveTerms,coeff_C_mul_X_pow,coeff_C] using hl 1
  · apply h
    simpa [consecutiveTerms,coeff_C_mul_X_pow,coeff_C] using hl 0

theorem combined {t : ℝ} (ht : Transcendental ℚ t) (m S : ℕ) (hs : 0 < S)
    (a b c d : Alg) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    let f := fun y : ℝ => y^(m+3)/S
    Transcendental ℚ (embed a*f t + embed b*deriv f t + embed c*deriv (deriv f) t + embed d) := by
  let : Algebra.IsAlgebraic ℚ Alg := algebraicClosure.isAlgebraic ℚ ℝ
  have h₁ : deriv (fun y : ℝ => y^(m+3)/S) = fun y => ((m+3:ℝ) * y^(m+2))/S := by
    funext y
    rw [deriv_div_const,deriv_pow_field]
    push_cast
    rfl
  have h₂ : deriv (fun y : ℝ => ((m+3:ℝ) * y^(m+2))/S) t =
      ((m+3:ℝ) * ((m+2:ℝ)*t^(m+1)))/S := by
    rw [deriv_div_const,deriv_const_mul_field,deriv_pow_field]
    push_cast
    rfl
  let P := consecutiveTerms m (a/S) (b*(m+3)/S) (c*(m+3)*(m+2)/S) d
  have hS : (S:Alg) ≠ 0 := by exact_mod_cast hs.ne'
  have h₃ : (m:Alg)+3 ≠ 0 := by exact_mod_cast (by omega : m+3 ≠ 0)
  have h₄ : (m:Alg)+2 ≠ 0 := by exact_mod_cast (by omega : m+2 ≠ 0)
  have hn : P.natDegree ≠ 0 := by
    apply nonconstant
    simpa [hS,h₃,h₄] using h
  have hp : P ≠ 0 := fun hz => hn (by rw [hz,natDegree_zero])
  have hq := (ht.extendScalars Alg).aeval P hn
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr hp))
  have he : aeval t P = embed a*(t^(m+3)/S) + embed b*(((m+3:ℝ)*t^(m+2))/S) +
      embed c*(((m+3:ℝ)*((m+2:ℝ)*t^(m+1)))/S) + embed d := by
    simp only [P,consecutiveTerms,map_add,map_mul,map_pow,aeval_X,aeval_C,map_div₀,
      map_natCast, map_ofNat,embed]
    ring_nf
  dsimp only
  rw [h₁,h₂,← he]
  exact hq.of_tower_top ℚ

/-- Every algebraic linear combination involving one of the three jet
differences is transcendental, even with an algebraic additive constant. -/
theorem joint_transcendence {r : ℕ} (hr : r < 5) {t : ℝ} (ht : Test (cycle r) t)
    (s : ℕ) (hs : 2 ≤ s) (a b c d : Alg) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    let f := wave (cycle r) s
    let z := witness (cycle r) t 0
    Transcendental ℚ (embed a*(f t - (2*(value r s z:ℝ)+cycle r (s+1))) +
      embed b*(deriv f t - 2*(tangent r s z:ℝ)) +
      embed c*(deriv (deriv f) t - 4*(second r s z:ℝ)) + embed d) := by
  let z := witness (cycle r) t 0
  let e : Alg := d - (a*(2*(value r s z:Alg)+cycle r (s+1)) +
    b*(2*(tangent r s z:Alg)) + c*(4*(second r s z:Alg)))
  obtain ⟨m,hm⟩ : ∃ m : ℕ, 2^s = m+3 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hs
    exact ⟨2^s-3,by omega⟩
  have ha := (properties r hr).1
  have hq := combined (test_transcendental ha ht) m _ (ha.scale_pos s) a b c e h
  have he : wave (cycle r) s = fun y : ℝ => y^(m+3)/scale (cycle r) s := by
    funext y
    rw [wave,hm]
  rw [← he] at hq
  convert hq using 1
  simp only [e,z,embed,map_sub,map_add,map_mul,map_ofNat,map_natCast,map_ratCast]
  ring_nf

end
end OddGreedy.PowerTest.Jets
