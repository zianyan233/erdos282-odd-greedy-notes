import Curves

/-!
# Critical values bound the length of simultaneous polynomial transports

All differentiations are formal. We work over an algebraic closure only
when taking a root of a single nonconstant fiber.
-/

namespace OddGreedy.PowerTest.Curves
open Polynomial Polynomial.Bivariate
noncomputable section
set_option maxHeartbeats 1200000

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {x z : L} {A B : K[X][Y]} {N : ℕ}

def pull (P R : K[X]) : K[X][Y] →+* K[X][Y] :=
  (compRingHom (R.map C)).comp (mapRingHom (compRingHom P))

lemma pull_swap (P R : K[X]) (A : K[X][Y]) :
    swap (pull P R A) = pull R P (swap A) := by
  suffices h : swap.toAlgHom.toRingHom.comp (pull P R) =
      (pull R P).comp swap.toAlgHom.toRingHom from DFunLike.congr_fun h A
  ext <;> simp [pull,swap_Y,swap_map_C,swap_C]

lemma pull_eval (P R : K[X]) (A : K[X][Y]) (x z : L) :
    aevalAeval x z (pull P R A) = aevalAeval (aeval x P) (aeval z R) A := by
  suffices h : (aevalAeval x z).toRingHom.comp (pull P R) =
      (aevalAeval (aeval x P) (aeval z R)).toRingHom from DFunLike.congr_fun h A
  ext <;> simp [pull]
  change aevalAeval x z (R.map C) = aeval z R
  rw [← swap_C,aevalAeval_swap,aevalAeval_C]

lemma pull_deriv (P R : K[X]) (A : K[X][Y]) :
    derivative (pull P R A) = (derivative R).map C * pull P R (derivative A) := by
  simp only [pull,RingHom.comp_apply,coe_compRingHom_apply,coe_mapRingHom,derivative_comp,
    derivative_map]

lemma eval_outer (A : K[X][Y]) (x z : L) :
    (A.map (aeval x).toRingHom).eval z = aevalAeval x z A := by
  suffices h : (evalRingHom z).comp (mapRingHom (aeval x).toRingHom) =
      (aevalAeval x z).toRingHom from DFunLike.congr_fun h A
  ext <;> simp

lemma outer_only (P : K[X]) (x z : L) :
    aevalAeval x z (P.map C) = aeval z P := by
  rw [← swap_C,aevalAeval_swap,aevalAeval_C]

def dx (A : K[X][Y]) := swap (derivative (swap A))

lemma dx_pull (P R : K[X]) (A : K[X][Y]) :
    dx (pull P R A) = C (derivative P) * pull P R (dx A) := by
  rw [dx,pull_swap,pull_deriv,map_mul,swap_map_C,pull_swap]
  rfl

lemma dx_mul (A B : K[X][Y]) : dx (A*B) = dx A * B + A * dx B := by
  simp only [dx,map_mul,derivative_mul,map_add,swap_swap_apply]

lemma constant_ne (hi : Irreducible A) (he : aevalAeval x z A = 0) (hz : z ≠ 0) :
    A.coeff 0 ≠ 0 := by
  intro h
  obtain ⟨B,hB⟩ := X_dvd_iff.mpr h
  have hu := (hi.isUnit_or_isUnit hB).resolve_left
    (not_isUnit_of_natDegree_pos _ (by rw [natDegree_X]; decide))
  rw [hB,map_mul,aevalAeval_Y] at he
  exact mul_ne_zero hz (hu.map (aevalAeval x z)).ne_zero he

variable [CharZero K]

lemma sep {P : K[X][Y]} (hp : 0 < P.natDegree) : ¬ P ∣ derivative P := by
  intro hd
  have hn := mt derivative_eq_zero.mp hp.ne'
  exact (natDegree_derivative_lt hp.ne').not_ge (natDegree_le_of_dvd hd hn)

def exceptional (A : K[X][Y]) := A.leadingCoeff * A.coeff 0 * resultant A (dx A)

lemma exceptional_ne (hi : Irreducible A) (he : aevalAeval x z A = 0) (hz : z ≠ 0)
    (hp : 0 < A.natDegree) (hq : 0 < (swap A).natDegree) : exceptional A ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)
    (constant_ne hi he hz)) (nonzero hi hp ?_)
  intro hd
  have hh := map_dvd swap hd
  rw [dx,swap_swap_apply] at hh
  exact sep hq hh

omit [CharZero K] in
lemma regular [IsAlgClosed L] (hp : 0 < A.natDegree) (hx : aeval x (exceptional A) ≠ 0) :
    ∃ z : L, z ≠ 0 ∧ aevalAeval x z A = 0 ∧ aevalAeval x z (dx A) ≠ 0 := by
  rw [exceptional,map_mul,map_mul] at hx
  have h₁ := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have h₂ := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  let p := A.map (aeval x).toRingHom
  have ht : 0 < p.natDegree := by
    unfold p
    rw [natDegree_map_of_leadingCoeff_ne_zero _ h₁]
    exact hp
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.mp ht).ne'
  have he : aevalAeval x z A = 0 := (eval_outer A x z).symm.trans hz
  refine ⟨z,?_,he,fun hd => right_ne_zero_of_mul hx (common hp he hd)⟩
  rintro rfl
  rw [← eval_outer,← coeff_zero_eq_eval_zero,coeff_map] at he
  exact h₂ he

omit [CharZero K] in
lemma transport {P R : K[X]} (hd : A ∣ pull P R B)
    (ha : aevalAeval x z A = 0) (hx : aevalAeval x z (dx A) ≠ 0)
    (hc : aeval x (derivative P) = 0) (hr : aeval z (derivative R) ≠ 0)
    (hp : 0 < B.natDegree) : aeval (aeval x P) (resultant B (derivative B)) = 0 := by
  obtain ⟨U,hu⟩ := hd
  have hx' := congrArg (fun T => aevalAeval x z (dx T)) hu
  rw [dx_pull,dx_mul,map_mul,aevalAeval_C,hc,zero_mul,map_add,map_mul,map_mul,ha,
    zero_mul,add_zero] at hx'
  have h₀ := (mul_eq_zero.mp hx'.symm).resolve_left hx
  apply common (z := aeval z R) hp
  · rw [← pull_eval,hu,map_mul,ha,zero_mul]
  have hz' := congrArg (fun T => aevalAeval x z (derivative T)) hu
  rw [pull_deriv,derivative_mul,map_mul,outer_only,pull_eval,map_add,map_mul,map_mul,
    ha,h₀,mul_zero,zero_mul,add_zero] at hz'
  exact (mul_eq_zero.mp hz').resolve_left hr

lemma power_regular (m : ℕ) (hm : 0 < m) (c : K) (hc : c ≠ 0) (hz : z ≠ 0) :
    aeval z (derivative (C c * X^m)) ≠ 0 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  simp only [derivative_C_mul,derivative_X_pow,map_mul,aeval_C,map_natCast,map_pow,aeval_X]
  exact mul_ne_zero ((_root_.map_ne_zero _).mpr hc)
    (mul_ne_zero (by exact_mod_cast hm.ne') (pow_ne_zero _ hz))

/-- The bound is independent of the degree of the transported maps. -/
theorem count {M : Type*} [Field M] [Algebra K M] [IsAlgClosed M]
    (x z : L) (hx : Transcendental K x) (hz : Transcendental K z)
    (ha : Irreducible A) (ha₀ : aevalAeval x z A = 0) (hb : Irreducible B)
    (h₁ : (swap B).natDegree ≤ N) (h₂ : B.natDegree ≤ N)
    (P : K[X]) (m : ℕ) (hm : 0 < m) (c : K) (hc : c ≠ 0)
    (ht : Transcendental K (aeval x P))
    (he : aevalAeval (aeval x P) (aeval z (C c * X^m)) B = 0)
    (S : Finset M) (hS : ∀ y ∈ S, ∃ u : M, aeval u P = y ∧ aeval u (derivative P) = 0) :
    S.card ≤ (exceptional A).natDegree + (N+N)*N := by
  classical
  have hpa := positive hx ha.ne_zero ha₀
  have hqa : 0 < (swap A).natDegree :=
    positive hz (by simpa using ha.ne_zero) (by rw [aevalAeval_swap,ha₀])
  have hpb := positive ht hb.ne_zero he
  have hd : A ∣ pull P (C c * X^m) B := divides hx ha ha₀ (by rw [pull_eval]; exact he)
  let f := algebraMap K M
  let E := (exceptional A).map f
  let F := (resultant B (derivative B)).map f
  have hE : E ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr
    (exceptional_ne ha ha₀ (by rintro rfl; exact hz isAlgebraic_zero) hpa hqa)
  have hF : F ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr
    (nonzero hb hpb (sep hpb))
  have hs : S ⊆ E.roots.toFinset.image (fun u => aeval u P) ∪ F.roots.toFinset := by
    intro y hy
    obtain ⟨u,rfl,hp⟩ := hS y hy
    by_cases hu : aeval u (exceptional A) = 0
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨u,Multiset.mem_toFinset.mpr ((mem_roots hE).mpr
        ((eval_map_algebraMap _ _).trans hu)),rfl⟩
    obtain ⟨w,hw,hw₀,hw'⟩ := regular hpa hu
    apply Finset.mem_union_right
    exact Multiset.mem_toFinset.mpr ((mem_roots hF).mpr ((eval_map_algebraMap _ _).trans
      (transport hd hw₀ hw' hp (power_regular m hm _ hc hw) hpb)))
  have hl := E.roots.toFinset_card_le.trans (card_roots' E)
  have hr := F.roots.toFinset_card_le.trans (card_roots' F)
  unfold E at hl
  rw [natDegree_map_eq_of_injective f.injective] at hl
  unfold F at hr
  rw [natDegree_map_eq_of_injective f.injective] at hr
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_le.trans hl) (hr.trans (output_degree h₁ h₂))))

end
end OddGreedy.PowerTest.Curves
