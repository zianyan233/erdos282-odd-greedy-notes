import MobiusR2
import AuditLocalR2

/-!
Conditional termination and an equivalence for the actual remainders in the
pinned problem. A label on the zero tail is assigned the default value one.
-/

namespace OddProjective
open OddAudit Erdos282 Filter

/-- The absolute remainder reconstructed from its reduced pair. -/
noncomputable def residual (x : ℚ) (m i : ℕ) : ℚ := (A x m i : ℚ) / B x m i

/-- On an infinite trajectory this is the chosen odd denominator.
On a pair of zero remainders it equals one. -/
noncomputable def label (x : ℚ) (m i : ℕ) : ℕ :=
  (residual x m i - residual x m (i+1)).den

noncomputable def observed (x : ℚ) (m i : ℕ) : ℚ :=
  label x m i - (B x m i : ℚ) / A x m i

/-- The linear fractional law is required only where both consecutive gaps
come from positive remainders. -/
def Law (x : ℚ) (m : ℕ) (u v w z : ℤ) : Prop :=
  (u:ℚ)*z - v*w ≠ 0 ∧
  ∀ i, 0 < A x m i → 0 < A x m (i+1) → 0 < A x m (i+2) →
    (w:ℚ)*observed x m i + z ≠ 0 ∧
    observed x m (i+1) * (w*observed x m i + z) = u*observed x m i + v

variable {x : ℚ} {m : ℕ} {d g : ℕ → ℕ} {u v w z : ℤ}

lemma label_eq (h : Trace (A x m) (B x m) d g) : label x m = d := by
  funext i
  have p (j : ℕ) : 0 < (B x m j : ℚ) := by exact_mod_cast (h.apos j).trans (h.proper j)
  have hp : (0:ℚ) < d i := by exact_mod_cast (show 0 < d i by have := h.dlarge i; omega)
  have ht : (A x m i : ℚ)*d i = B x m i + g i*(A x m (i+1) : ℚ) := by
    exact_mod_cast (h.step i).eq
  have hb : (B x m i : ℚ)*d i = g i*(B x m (i+1) : ℚ) := by
    exact_mod_cast (h.step i).eq'
  have eq : residual x m i - residual x m (i+1) = (d i : ℚ)⁻¹ := by
    unfold residual
    rw [div_sub_div _ _ (p i).ne' (p (i+1)).ne']
    rw [← one_div,div_eq_div_iff (mul_ne_zero (p i).ne' (p (i+1)).ne') hp.ne']
    linear_combination (B x m (i+1):ℚ)*ht - (A x m (i+1):ℚ)*hb
  unfold label
  rw [eq,Rat.den_inv_of_ne_zero hp.ne']
  simp

theorem law_two (h : Trace (A x m) (B x m) d g) (hl : Law x m u v w z) :
    ∀ i, gap (A x m) g (i+2) = gap (A x m) g i := by
  apply h.two_iff.mpr
  have he : observed x m = gap (A x m) g := by
    funext i
    rw [observed,label_eq h,h.gap_actual]
  have info (i : ℕ) := hl.2 i (h.apos i) (h.apos (i+1)) (h.apos (i+2))
  simp only [he] at info
  exact projective h (A := u) (B := v) (C := w) (D := z)
    ⟨hl.1, fun i => (info i).1, fun i => (info i).2⟩

/-- On each modulus one arithmetic progression at the given stride has
eventually periodic residues. The offset, onset and period may depend on M. -/
def Samples (d : ℕ → ℕ) (q : ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → ∃ r n k : ℕ, 0 < k ∧ ∀ j ≥ n,
    (d (r+q*(j+k)) : ZMod M) = d (r+q*j)

/-- The exact upstream conclusion on the projective class, characterized
by residue recurrence along even a single stride. -/
theorem termination_iff (hx : x ∈ Set.Ioo (0:ℚ) 1) (ho : Odd x.den) (hm : 6 ≤ m)
    (hl : Law x m u v w z) :
    (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0) ↔
      ∃ q : ℕ, 0 < q ∧ Samples (label x m) q := by
  constructor
  · intro hz
    obtain ⟨n,hn⟩ := eventually_atTop.mp hz
    have hr (i : ℕ) (hi : n ≤ i) : residual x m i = 0 := by
      have he : greedyUnitFractionRem {n | Odd n} x (m+i) = 0 := hn _ (by omega)
      simp [residual,A,B,OddGreedy.Forced.U,OddGreedy.Forced.V,OddGreedy.Forced.num,he]
    refine ⟨1,by decide,fun M _ => ⟨0,n,1,by decide,fun j hj => ?_⟩⟩
    simp only [label,zero_add,one_mul,hr j hj,hr (j+1) (by omega),hr (j+1+1) (by omega)]
  · rintro ⟨q,hq,per⟩
    by_contra bad
    obtain ⟨e,f,h⟩ := upstream hx ho bad hm
    rw [label_eq h] at per
    obtain ⟨M,hM,ob⟩ := h.no_sampled_period (law_two h hl) q hq
    obtain ⟨r,n,k,hk,st⟩ := per M hM
    obtain ⟨j,hj,ne⟩ := ob r n k hk
    exact ne (st j hj)

#print axioms label_eq
#print axioms law_two
#print axioms termination_iff
end OddProjective
