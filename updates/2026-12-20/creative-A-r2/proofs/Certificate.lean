import FormalConjectures.ErdosProblems.«282»

/-!
A conditional verifier for inverse constructions. No witness is assumed
outside the hypotheses of these theorems. The upstream target enters only
through its type and the definition of the remainder.
-/

namespace OddCertificate
open Erdos282 Filter Polynomial

variable {S : Type*}

/-- Positive remainders at every time for a machine giving odd labels
and positive gaps. The set A can retain gaps from previously used labels. -/
theorem replay (D s : S → ℚ) (nextState : S → S)
    (oddLabel : ∀ z, ∃ k : ℤ, D z = 2 * k + 1)
    (gap : ∀ z, 0 < s z ∧ s z < 2)
    (step : ∀ z, (D (nextState z) - s (nextState z)) * s z = D z * (D z - s z))
    (t : ℕ) (z : S) (start : 2 < D z - s z)
    (A : Set ℕ) (sub : ∀ m ∈ A, Odd m)
    (fresh : ∀ m : ℕ, Odd m → D z - s z ≤ m → m ∈ A) :
    0 < greedyUnitFractionRem A (1 / (D z - s z)) t := by
  induction t generalizing z A with
  | _ =>
    obtain ⟨k,hk⟩ := oddLabel z
    obtain ⟨hs,hs'⟩ := gap z
    have hy : 0 < D z - s z := by linarith
    have hd : 2 < D z := by linarith
    have hk0 : 0 ≤ k := by
      have : 0 ≤ (k : ℚ) := by linarith
      exact_mod_cast this
    let d := 2 * k.toNat + 1
    have he : (d : ℚ) = D z := by
      unfold d
      rw [hk]
      push_cast
      rw [show (k.toNat : ℚ) = (k : ℚ) from by exact_mod_cast Int.toNat_of_nonneg hk0]
    have ho : Odd d := ⟨k.toNat, rfl⟩
    have hx : 0 < 1 / (D z - s z) := by positivity
    have choose : sInf {m : ℕ | m ∈ A ∧ 1 / (1 / (D z - s z)) ≤ m} = d := by
      rw [one_div_div, div_one]
      apply IsLeast.csInf_eq
      have ht : D z - s z ≤ (d : ℚ) := by linarith
      refine ⟨⟨fresh d ho ht, ht⟩, ?_⟩
      intro m hm
      have hm' : D z - s z ≤ (m : ℚ) := hm.2
      obtain ⟨v, hv⟩ := sub m hm.1
      by_contra! hlt
      have hu : m + 2 ≤ d := by unfold d at *; omega
      have : (m : ℚ) + 2 ≤ d := by exact_mod_cast hu
      linarith
    have eq := step z
    have rise : D z < D (nextState z) - s (nextState z) := by
      apply lt_of_mul_lt_mul_right _ hs.le
      rw [eq]
      exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have hstart := hd.trans rise
    have hn : 0 < D (nextState z) - s (nextState z) := by linarith
    have hm : 0 < D z := by linarith
    have substep : 1 / (D z - s z) - 1 / (d:ℚ) =
        1 / (D (nextState z) - s (nextState z)) := by
      rw [he]
      field_simp
      nlinarith [eq]
    rw [greedyUnitFractionRem, if_neg hx.not_ge]
    simp only [choose, substep]
    first
    | exact one_div_pos.mpr hn
    | rename_i t ih
      apply ih _ hstart _ (fun m h => sub m h.1)
      intro m hm' hle
      have hlt : (d:ℚ) < m := by linarith
      exact ⟨fresh m hm' (by linarith), (show m ≠ d by exact_mod_cast hlt.ne')⟩

theorem refute_of_machine (D s : S → ℚ) (nextState : S → S)
    (oddLabel : ∀ z, ∃ k : ℤ, D z = 2 * k + 1)
    (gap : ∀ z, 0 < s z ∧ s z < 2)
    (step : ∀ z, (D (nextState z) - s (nextState z)) * s z = D z * (D z - s z))
    (z : S) (start : 2 < D z - s z) (den : Odd (1 / (D z - s z)).den) :
    ¬ (type_of% @Erdos282.erdos_282) := by
  intro stop
  have hlt : 1 < D z - s z := by linarith
  have hx : 1 / (D z - s z) ∈ Set.Ioo (0:ℚ) 1 :=
    ⟨one_div_pos.mpr (by linarith), (div_lt_iff₀ (by linarith : 0 < D z - s z)).mpr (by linarith)⟩
  obtain ⟨t, ht⟩ := eventually_atTop.mp (@stop _ hx den)
  have eq : greedyUnitFractionRem {m | Odd m} (1 / (D z - s z)) t = 0 := ht t le_rfl
  exact (replay D s nextState oddLabel gap step t z start {m | Odd m}
    (fun _ hm => hm) (fun _ hm _ => hm)).ne' eq

noncomputable def liftZ (P : ℤ[X]) : ℚ[X] := P.map (Int.castRingHom ℚ)
noncomputable def label (P : ℤ[X]) : ℚ[X] := C 2 * liftZ P + 1

private theorem lift_eval (P : ℤ[X]) (t : ℤ) :
    (liftZ P).eval (t:ℚ) = (↑(P.eval t) : ℚ) :=
  by exact eval_map_apply (f := Int.castRingHom ℚ) (p := P) t

private theorem label_eval (P : ℤ[X]) (t : ℤ) :
    (label P).eval (t:ℚ) = 2 * (↑(P.eval t) : ℚ) + 1 := by
  rw [label, eval_add, eval_mul, eval_C, lift_eval, eval_one]

/-- A finite list of coefficient identities suffices. The phase callback
may cycle through the indices, keeping the parameter unchanged except at
the last phase. P stores half of the odd label minus one half. -/
theorem refute_of_polynomials {ι : Type*} [Finite ι]
    (P U : ι → ℤ[X]) (s : ι → ℚ) (nextPhase : ι → ι)
    (gap : ∀ i, 0 < s i ∧ s i < 2)
    (identities : ∀ i,
      ((label (P (nextPhase i))).comp (liftZ (U i)) - C (s (nextPhase i))) * C (s i) =
      label (P i) * (label (P i) - C (s i)))
    (i : ι) (t : ℤ)
    (start : 2 < (label (P i)).eval (t:ℚ) - s i)
    (den : Odd (1 / ((label (P i)).eval (t:ℚ) - s i)).den) :
    ¬ (type_of% @Erdos282.erdos_282) := by
  refine refute_of_machine (S := ι × ℤ)
    (fun z => (label (P z.1)).eval (z.2:ℚ)) (fun z => s z.1)
    (fun z => (nextPhase z.1, (U z.1).eval z.2))
    (fun z => ⟨(P z.1).eval z.2, label_eval _ _⟩)
    (fun z => gap z.1) ?_ (i,t) start den
  rintro ⟨j,u⟩
  have he := congrArg (fun f : ℚ[X] => f.eval (u:ℚ)) (identities j)
  simpa only [eval_mul, eval_sub, eval_comp, eval_C, lift_eval] using he

#print axioms replay
#print axioms refute_of_machine
#print axioms refute_of_polynomials
end OddCertificate
