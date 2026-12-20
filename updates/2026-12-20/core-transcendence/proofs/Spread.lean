import Dyadic

/-! # A polynomial cannot converge to zero on all late dyadic returns -/

namespace OddGreedy.PowerTest.Dyadic
open Filter Topology Forced Polynomial
noncomputable section

lemma distance (x y k : ℕ) :
    ‖(y : ℤ_[2]) - x‖ ≤ ((2:ℝ)⁻¹)^k ↔ x ≡ y [MOD 2^k] := by
  have h := PadicInt.norm_int_le_pow_iff_dvd (p := 2) (n := k) (k := (y : ℤ)-x)
  rw [Nat.modEq_iff_dvd]
  simpa only [Int.cast_sub,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat,zpow_neg,
    zpow_natCast,inv_pow] using h

variable {b : ℕ → ℕ}

/-- This holds even for a polynomial with arbitrary dyadic integer coefficients. -/
theorem spread (h : Chain word b) (P : Polynomial ℤ_[2]) (hp : P ≠ 0) :
    ¬ Tendsto (fun i => P.eval (point b i : ℤ_[2])) atTop (𝓝 0) := by
  classical
  intro ht
  let R := P.roots.toFinset
  have hh : ∀ᶠ k : ℕ in atTop, ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      ((2:ℝ)⁻¹)^k < ‖y-x‖ := by
    apply (eventually_all_finite R.finite_toSet).mpr
    intro x _
    apply (eventually_all_finite R.finite_toSet).mpr
    intro y _
    by_cases he : x = y
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have ht' := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1)
    exact (ht'.eventually (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))))).mono
      fun _ hl _ => hl
  obtain ⟨k,hk,hR⟩ := ((eventually_ge_atTop 34).and hh).exists
  choose i hi j hj e using fun N => bands h k N hk
  let s (N : ℕ) : ℤ_[2] × ℤ_[2] := (point b (i N),point b (j N))
  obtain ⟨⟨x,y⟩,f,hf,hs⟩ := CompactSpace.tendsto_subseq s
  rw [nhds_prod_eq] at hs
  have hx : x ∈ R := by
    unfold R
    rw [Multiset.mem_toFinset,mem_roots hp]
    exact tendsto_nhds_unique (P.continuous.continuousAt.tendsto.comp hs.fst)
      (ht.comp ((tendsto_atTop_mono hi tendsto_id).comp hf.tendsto_atTop))
  have hy : y ∈ R := by
    unfold R
    rw [Multiset.mem_toFinset,mem_roots hp]
    exact tendsto_nhds_unique (P.continuous.continuousAt.tendsto.comp hs.snd)
      (ht.comp ((tendsto_atTop_mono hj tendsto_id).comp hf.tendsto_atTop))
  have hn : Tendsto (fun n => ‖(s (f n)).2 - (s (f n)).1‖) atTop (𝓝 ‖y-x‖) :=
    (hs.snd.sub hs.fst).norm
  have hu : ‖y-x‖ ≤ ((2:ℝ)⁻¹)^k := le_of_tendsto hn (Eventually.of_forall
    fun n => (distance _ _ _).mpr (e (f n)).1)
  have hl : ((2:ℝ)⁻¹)^(k+32) ≤ ‖y-x‖ := ge_of_tendsto hn (Eventually.of_forall
    fun n => le_of_not_ge (mt (distance _ _ _).mp (e (f n)).2))
  have he : x = y := Classical.byContradiction fun hh' => (hR _ hx _ hy hh').not_ge hu
  rw [he,sub_self,norm_zero] at hl
  exact (show 0 < ((2:ℝ)⁻¹)^(k+32) by positivity).not_ge hl

/-- No fixed nonzero integral polynomial is divisible by unbounded
powers of two on the entire tail. -/
theorem no_divergence (h : Chain word b) (P : Polynomial ℤ) (hp : P ≠ 0) :
    ¬ (∀ k : ℕ, ∀ᶠ i in atTop, (2:ℤ)^k ∣ P.eval (point b i)) := by
  intro hd
  have hn : P.map (Int.castRingHom ℤ_[2]) ≠ 0 := by
    exact (Polynomial.map_ne_zero_iff (f := Int.castRingHom ℤ_[2]) Int.cast_injective).mpr hp
  apply spread h _ hn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := PadicInt.exists_pow_neg_lt 2 hε
  filter_upwards [hd k] with i hi
  rw [dist_zero_right,eval_map]
  have he := Polynomial.eval₂_at_apply (p := P) (Int.castRingHom ℤ_[2]) (point b i)
  simp only [Int.coe_castRingHom,Int.cast_natCast] at he
  rw [he]
  exact lt_of_le_of_lt (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (n := k) |>.mpr
    (by simpa using hi)) hk

end
end OddGreedy.PowerTest.Dyadic
