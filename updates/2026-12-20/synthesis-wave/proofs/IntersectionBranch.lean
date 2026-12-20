import IntersectionCritical

/-!
# The critical-value obstruction for a power map and a block of greedy maps

This verifies the last finite step of the transcendence argument. The
curve identity and the univariate exceptional polynomials are hypotheses.
-/

namespace OddGreedy.PowerTest.Branch
open OddGreedy.Critical
noncomputable section

def stage (e : Edge) (z : ℂ) : ℂ := z * (z + e.r) / (e.a * e.g : ℂ)

def block : List Edge → ℂ → ℂ
  | [], z => z
  | e :: l, z => block l (stage e z)

lemma lift_run (l : List Edge) (q : ℚ) :
    (run l q : ℂ) = block l (q : ℂ) := by
  induction l generalizing q with
  | nil => rfl
  | cons e l ih =>
    rw [run, block, ih, step, stage]
    push_cast
    rfl

lemma onto_stage (e : Edge) (y : ℂ) : ∃ z, stage e z = y := by
  have hn : (e.a * e.g : ℂ) ≠ 0 := by exact_mod_cast e.qpos.ne'
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq
    ((e.r : ℂ)^2 + 4*y*e.a*e.g) (by decide : 0 < 2)
  refine ⟨(w-e.r)/2, ?_⟩
  rw [stage, div_eq_iff hn]
  linear_combination hw / 4

lemma diff_stage (e : Edge) (z : ℂ) :
    HasDerivAt (stage e) ((2*z+e.r)/(e.a*e.g : ℂ)) z := by
  have hh := ((hasDerivAt_id' z).mul ((hasDerivAt_id' z).add_const (e.r : ℂ))).div_const
    (e.a*e.g : ℂ)
  change HasDerivAt (stage e) ((1 * (z+e.r) + z*1)/(e.a*e.g : ℂ)) z at hh
  convert hh using 1
  ring

lemma diff_block (l : List Edge) (z : ℂ) : DifferentiableAt ℂ (block l) z := by
  induction l generalizing z with
  | nil => exact differentiableAt_id
  | cons e l ih =>
    exact (ih (stage e z)).comp z (diff_stage e z).differentiableAt

lemma hit (l : List Edge) {q : ℚ} (hq : q ∈ images l) :
    ∃ z : ℂ, block l z = q ∧ HasDerivAt (block l) 0 z := by
  induction l with
  | nil => simp [images] at hq
  | cons e l ih =>
    rw [images, List.mem_cons] at hq
    rcases hq with rfl | hq
    · let z : ℂ := -(e.r : ℂ) / 2
      refine ⟨z,?_,?_⟩
      · rw [block, lift_run, critical_eq, step, stage]
        push_cast
        rfl
      · have hz : HasDerivAt (stage e) 0 z := by
          convert diff_stage e z using 1
          unfold z
          ring
        have hh := (diff_block l (stage e z)).hasDerivAt.comp z hz
        rw [mul_zero] at hh
        exact hh
    · obtain ⟨y,hy,hdy⟩ := ih hq
      obtain ⟨z,hz⟩ := onto_stage e y
      refine ⟨z,by rw [block,hz,hy],?_⟩
      have hh := hdy.comp_of_eq z (diff_stage e z) hz.symm
      rw [zero_mul] at hh
      exact hh

lemma length_images (l : List Edge) : (images l).length = l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [images,ih]

/-- The two partial derivatives needed at each point. -/
structure Smooth (A : ℂ → ℂ → ℂ) : Prop where
  x : ∀ z, Differentiable ℂ (A z)
  z : ∀ x, Differentiable ℂ (fun z => A z x)

/-- The fiber over x has a nonzero point with nonzero X partial derivative. -/
def Regular (A : ℂ → ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ z : ℂ, z ≠ 0 ∧ A z x = 0 ∧ deriv (A z) x ≠ 0

/-- The fiber over y has a point with zero Z partial derivative. -/
def BranchValue (B : ℂ → ℂ → ℂ) (y : ℂ) : Prop :=
  ∃ z : ℂ, B z y = 0 ∧ deriv (fun w => B w y) z = 0

variable {A B U : ℂ → ℂ → ℂ} {R P : ℂ → ℂ}

lemma transport (ha : Smooth A) (hb : Smooth B) (hu : Smooth U)
    (he : ∀ z x, B (R z) (P x) = A z x * U z x)
    (hr : ∀ z : ℂ, z ≠ 0 → ∃ w, w ≠ 0 ∧ HasDerivAt R w z)
    {x : ℂ} (hp : HasDerivAt P 0 x) (hx : Regular A x) :
    BranchValue B (P x) := by
  obtain ⟨z,hz,ha0,ha'⟩ := hx
  have h₁ := (hb.x (R z) (P x)).hasDerivAt.comp x hp
  have h₂ := (ha.x z x).hasDerivAt.mul (hu.x z x).hasDerivAt
  have h₃ : B (R z) ∘ P = A z * U z := funext (he z)
  rw [h₃] at h₁
  have h₄ := h₂.unique h₁
  rw [ha0,zero_mul,add_zero,mul_zero] at h₄
  have hu0 := (mul_eq_zero.mp h₄).resolve_left ha'
  refine ⟨R z,by rw [he,ha0,zero_mul],?_⟩
  obtain ⟨w,hw,hr'⟩ := hr z hz
  have h₅ := (hb.z (P x) (R z)).hasDerivAt.comp z hr'
  have h₆ := (ha.z x z).hasDerivAt.mul (hu.z x z).hasDerivAt
  have h₇ : (fun w => B w (P x)) ∘ R = (fun w => A w x) * (fun w => U w x) :=
    funext (fun w => he w x)
  rw [h₇] at h₅
  have h₈ := h₅.unique h₆
  simp only [ha0,hu0,mul_zero,zero_mul,add_zero] at h₈
  exact (mul_eq_zero.mp h₈).resolve_right hw

/-- For two curves related by a power map and a reduced greedy block,
exceptional polynomials for the two projections must pay for each step. -/
theorem bound (l : List Edge) {m : ℕ} (hm : 0 < m) {c : ℂ} (hc : c ≠ 0)
    (ha : Smooth A) (hb : Smooth B) (hu : Smooth U)
    (he : ∀ z x, B (z^m/c) (block l x) = A z x * U z x)
    (E F : Polynomial ℂ) (hE : E ≠ 0) (hF : F ≠ 0)
    (h₁ : ∀ x, E.eval x ≠ 0 → Regular A x)
    (h₂ : ∀ y, BranchValue B y → F.eval y = 0) :
    l.length ≤ E.natDegree + F.natDegree := by
  classical
  let R := fun z : ℂ => z^m/c
  have hr (z : ℂ) (hz : z ≠ 0) : ∃ w, w ≠ 0 ∧ HasDerivAt R w z := by
    refine ⟨_,?_,(hasDerivAt_pow m z).div_const c⟩
    exact div_ne_zero (mul_ne_zero (by exact_mod_cast hm.ne') (pow_ne_zero _ hz)) hc
  let S := (images l).toFinset
  let T := E.roots.toFinset.image (block l) ∪ F.roots.toFinset
  have hcS : S.card = l.length := by
    rw [show S = (images l).toFinset by rfl, List.toFinset_card_of_nodup
      (distinct_critical_images l),length_images]
  have hout : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun q : ℚ => (q : ℂ))
    · intro q hq
      obtain ⟨x,hx,hd⟩ := hit l (List.mem_toFinset.mp hq)
      change (q : ℂ) ∈ T
      rw [← hx]
      by_cases h : E.eval x = 0
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨x, Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hE).mpr h),rfl⟩
      · apply Finset.mem_union_right
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF).mpr
          (h₂ _ (transport ha hb hu he hr hd (h₁ x h))))
    · intro q _ q' _ hh
      change (q : ℂ) = (q' : ℂ) at hh
      exact_mod_cast hh
  have hE' := E.roots.toFinset_card_le.trans (Polynomial.card_roots' E)
  have hF' := F.roots.toFinset_card_le.trans (Polynomial.card_roots' F)
  rw [← hcS]
  exact hout.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans hE') hF'))

end
end OddGreedy.PowerTest.Branch

#print axioms OddGreedy.PowerTest.Branch.bound
