import FormalConjectures.ErdosProblems.«282»

/-!
# Fourier transfer from collisions and digit moments

This file proves the finite inequalities used in §1.2 of INTERSECTION.md.
The residue maps and conditional Fourier sums are arbitrary. In particular
the argument allows a different digit tree for each middle word. The
geometric hypotheses on branches and the Fourier expansion are separate.
-/

namespace OddGreedy.Fourier

open Finset

variable {α β τ : Type*} [Fintype τ]

/-- Hölder's inequality in the permutation case used for one digit. Each
of the factors has the same list of magnitudes in some order. -/
theorem digit_holder (I : Finset α) (hI : I.Nonempty)
    (X : τ → ℝ) (hX : ∀ t, 0 ≤ X t) (e : α → Equiv.Perm τ) :
    (∑ t, ∏ i ∈ I, X (e i t)) ≤ ∑ t, X t ^ I.card := by
  have hn := card_pos.mpr hI
  have hR : 0 < (I.card : ℝ) := by exact_mod_cast hn
  have aux (t : τ) :
      (∏ i ∈ I, X (e i t)) * I.card ≤ ∑ i ∈ I, X (e i t) ^ I.card := by
    have h := Real.geom_mean_le_arith_mean I (fun _ => 1)
      (fun i => X (e i t)^I.card) (fun _ _ => zero_le_one)
      (by simpa using hR) (fun i _ => pow_nonneg (hX _) _)
    simp only [one_mul, Real.rpow_one, sum_const, nsmul_eq_mul, mul_one] at h
    rw [prod_pow, Real.pow_rpow_inv_natCast (prod_nonneg (fun _ _ => hX _)) hn.ne'] at h
    exact (le_div_iff₀ hR).mp h
  apply (mul_le_mul_iff_left₀ hR).mp
  rw [sum_mul]
  refine (sum_le_sum (fun t _ => aux t)).trans_eq ?_
  rw [sum_comm]
  have eq (i : α) : (∑ t, X (e i t)^I.card) = ∑ t, X t^I.card :=
    Equiv.sum_comp (e i) (fun t => X t ^ I.card)
  rw [sum_congr rfl (fun i _ => eq i), sum_const, nsmul_eq_mul, mul_comm]

variable [DecidableEq τ]

/-- Counting equal slopes directly gives the sum of squares of the
unnormalized multiplicities. -/
theorem collision_identity (U : Finset α) (V : Finset β) (c : α → β → τ) :
    (∑ v ∈ V, ∑ t : τ, (U.filter fun u => c u v = t).card ^ 2) =
      ∑ u ∈ U, ∑ u' ∈ U, (V.filter fun v => c u v = c u' v).card := by
  have aux (v : β) :
      (∑ t : τ, (U.filter fun u => c u v = t).card ^ 2) =
        ∑ u ∈ U, ∑ u' ∈ U, if c u v = c u' v then 1 else 0 := by
    rw [← sum_fiberwise U (fun u => c u v)
      (fun u => ∑ u' ∈ U, if c u v = c u' v then 1 else 0)]
    refine sum_congr rfl (fun t _ => ?_)
    have he : ∀ u ∈ U.filter (fun u => c u v = t),
        (∑ u' ∈ U, if c u v = c u' v then 1 else 0) =
          (U.filter fun u => c u v = t).card := by
      intro u hu
      rw [(mem_filter.mp hu).2, card_filter]
      simp [eq_comm]
    rw [sum_congr rfl he, sum_const, smul_eq_mul, sq]
  rw [sum_congr rfl (fun v _ => aux v), sum_comm]
  refine sum_congr rfl (fun u _ => ?_)
  rw [sum_comm]
  exact sum_congr rfl (fun u' _ => (card_filter _ _).symm)

lemma group_sum (U : Finset α) (V : Finset β) (c : α → β → τ)
    (f : β → τ → ℝ) :
    (∑ u ∈ U, ∑ v ∈ V, f v (c u v)) =
      ∑ v ∈ V, ∑ t : τ, ((U.filter fun u => c u v = t).card : ℝ) * f v t := by
  rw [sum_comm]
  refine sum_congr rfl (fun v _ => ?_)
  rw [← sum_fiberwise U (fun u => c u v) (fun u => f v (c u v))]
  refine sum_congr rfl (fun t _ => ?_)
  rw [sum_congr rfl (show ∀ u ∈ U.filter (fun u => c u v = t),
    f v (c u v) = f v t from fun _ hu => by rw [(mem_filter.mp hu).2])]
  simp

/-- Unnormalized Cauchy–Schwarz after grouping the equal slopes. -/
theorem collision_bound (U : Finset α) (V : Finset β) (c : α → β → τ)
    (f : β → τ → ℝ) (r K : ℕ) (M : ℝ)
    (hc : (∑ u ∈ U, ∑ u' ∈ U, (V.filter fun v => c u v = c u' v).card) ≤ K)
    (hm : ∀ v ∈ V, (∑ t : τ, f v t ^ (2*r)) ≤ M) :
    (∑ u ∈ U, ∑ v ∈ V, f v (c u v)^r)^2 ≤ (K : ℝ) * (V.card * M) := by
  let N := fun z : β × τ => ((U.filter fun u => c u z.1 = z.2).card : ℝ)
  let F := fun z : β × τ => (f z.1 z.2)^r
  have h₁ : (∑ z ∈ V ×ˢ univ, N z ^ 2) ≤ (K : ℝ) := by
    rw [sum_product]
    unfold N
    rw [← collision_identity] at hc
    exact_mod_cast hc
  have h₂ : (∑ z ∈ V ×ˢ univ, F z ^ 2) ≤ V.card * M := by
    rw [sum_product]
    unfold F
    simp only [← pow_mul, Nat.mul_comm r 2]
    exact (sum_le_sum hm).trans_eq (by simp)
  have h₃ := sum_mul_sq_le_sq_mul_sq (V ×ˢ univ) N F
  rw [sum_product] at h₃
  rw [group_sum U V c (fun v t => (f v t)^r)]
  exact h₃.trans (mul_le_mul h₁ h₂ (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))

/-- Finite transfer from the middle-word collision bound and the moment
at each middle word. A norm bound suffices for the conditional phases. -/
theorem transfer (U : Finset α) (V : Finset β) (hu : U.Nonempty) (hv : V.Nonempty)
    (c : α → β → τ) (z : α → β → ℂ) (f : β → τ → ℝ)
    (r K : ℕ) (M : ℝ) (hz : ∀ u ∈ U, ∀ v ∈ V, ‖z u v‖ ≤ f v (c u v))
    (hc : (∑ u ∈ U, ∑ u' ∈ U, (V.filter fun v => c u v = c u' v).card) ≤ K)
    (hm : ∀ v ∈ V, (∑ t : τ, f v t ^ (2*r)) ≤ M) :
    (‖∑ u ∈ U, ∑ v ∈ V, z u v‖ / (U.card * (V.card : ℝ)))^(2*r) ≤
      (K : ℝ) / ((U.card : ℝ)^2 * V.card) * M := by
  let D : ℝ := U.card * (V.card : ℝ)
  have hu' : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hu)
  have hv' : 0 < (V.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hv)
  have hD : 0 < D := mul_pos hu' hv'
  let Y : α × β → ℝ := fun x => f x.2 (c x.1 x.2)
  have yn : ∀ x ∈ U ×ˢ V, 0 ≤ Y x := by
    rintro ⟨u,v⟩ hx
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    exact (norm_nonneg _).trans (hz u h₁ v h₂)
  have htriangle : ‖∑ u ∈ U, ∑ v ∈ V, z u v‖ ≤ ∑ x ∈ U ×ˢ V, Y x := by
    rw [sum_product]
    refine (norm_sum_le _ _).trans (sum_le_sum fun u h₁ => ?_)
    exact (norm_sum_le _ _).trans (sum_le_sum (hz u h₁))
  have hsum : (∑ _ ∈ U ×ˢ V, D⁻¹) = 1 := by
    simp only [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul]
    exact mul_inv_cancel₀ hD.ne'
  have hj := (convexOn_pow (𝕜 := ℝ) r).map_sum_le (p := Y)
    (fun _ _ => inv_nonneg.mpr hD.le) hsum yn
  simp only [smul_eq_mul, ← mul_sum] at hj
  have htri : ‖∑ u ∈ U, ∑ v ∈ V, z u v‖ / D ≤ D⁻¹ * ∑ x ∈ U ×ˢ V, Y x := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left htriangle (inv_nonneg.mpr hD.le)
  have hpower := (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hD.le) htri r).trans hj
  have hsquare := pow_le_pow_left₀ (pow_nonneg (div_nonneg (norm_nonneg _) hD.le) r)
    hpower 2
  rw [← pow_mul, Nat.mul_comm r 2, mul_pow, sum_product] at hsquare
  refine hsquare.trans ((mul_le_mul_of_nonneg_left (collision_bound U V c f r K M hc hm)
    (sq_nonneg D⁻¹)).trans_eq ?_)
  unfold D
  field_simp

/-- With balanced binary words, the bound decays exponentially for M < 2.
The collision premise has exactly the indexing of Intersection.collision13. -/
theorem balanced {m r : ℕ} {M : ℝ} (c : ℕ → ℕ → τ) (z : ℕ → ℕ → ℂ)
    (f : ℕ → τ → ℝ)
    (hz : ∀ u ∈ range (2^m), ∀ v ∈ range (2^m), ‖z u v‖ ≤ f v (c u v))
    (hc : (∑ u ∈ range (2^m), ∑ t ∈ range (2^m),
      ((range (2^m)).filter fun v => c u v = c t v).card) ≤ 4*(m+1)*2^(2*m))
    (hm : ∀ v ∈ range (2^m), (∑ t : τ, f v t ^ (2*r)) ≤ M^m) :
    (‖∑ u ∈ range (2^m), ∑ v ∈ range (2^m), z u v‖ / (2:ℝ)^(2*m))^(2*r) ≤
      4 * ((m : ℝ)+1) * (M/2)^m := by
  have hne : (range (2^m)).Nonempty := nonempty_range_iff.mpr (by positivity)
  have hb := transfer _ _ hne hne c z f r _ _ hz hc hm
  simp only [card_range, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_mul' (2:ℝ) 2 m] at hb
  rw [pow_mul' (2:ℝ) 2 m, sq]
  exact hb.trans_eq (by rw [div_pow]; field_simp)

end OddGreedy.Fourier

#print axioms OddGreedy.Fourier.digit_holder
#print axioms OddGreedy.Fourier.collision_identity
#print axioms OddGreedy.Fourier.collision_bound
#print axioms OddGreedy.Fourier.transfer
#print axioms OddGreedy.Fourier.balanced
