import Classification
import PrimeSupport

/-!
# Reduction of the full conjecture

Bounded primitive symbols force an actual scaled tail of the passing
word. In the complementary case the restart can begin at 43 or higher.
-/

namespace OddGreedy.PowerTest
open Erdos282 Forced Filter Box42

/-- The same passing parameter, shifted and divided by one fixed odd
integer, passes on the identified cycle. -/
theorem test_scaled_cycle {a : ℕ → ℕ} {t : ℝ} (ha : Word a) (ht : Test a t)
    {B T : ℕ} (hi : B ≤ 42) (cap : ∀ i ≥ T, primitiveSymbol a i ≤ B) :
    ∃ s ≥ T, ∃ r < 5, peak r ≤ B ∧ (∀ i, primitiveSymbol a (s+i) = cycle r i) ∧
      ∃ G : ℕ, 0 < G ∧ Odd G ∧ (∀ i, a (s+i) = G * cycle r i) ∧
        Test (cycle r) (wave a s t / G) := by
  obtain ⟨b,hb,he⟩ := ((test_iff ha).mp ht).realized ha
  obtain ⟨hx,ho,_⟩ := hb.state_bounds ha 0
  have hu (i) : U (state a b 0) i = primitiveSymbol a (i+1) := by
    unfold U
    rw [hb.initial ha]
    obtain ⟨_,_,_,_,_,eq⟩ := hb.common ha (i+1)
    exact eq.symm
  obtain ⟨k,hk,r,hr,hm,hw,hv⟩ := forced_bounded_cycle hx ho (hb.failure ha) hi
    (T := T) (fun i hi => by rw [hu]; exact cap _ (by omega))
  let s := k+1
  let v i := V (state a b 0) (k+i)
  have hd (i) : (state a b (s+i)).den = v i := by
    unfold s v V
    rw [hb.initial ha,show k+i+1 = k+1+i by omega]
  have hn (i) : primitiveSymbol a (s+i) = cycle r i := by
    rw [show s+i = k+i+1 by unfold s; omega,← hu,hw]
  choose g hp hg h₁ h₂ h₃ using fun i => hb.common ha (s+i)
  have ua (i) : a (s+i) = g i * cycle r i := (h₁ i).trans (by rw [← h₃,hn])
  have ub (i) : b (s+i) = g i * v i := (h₂ i).trans (by rw [hd])
  have eq (i) : g i = g 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      refine Eq.trans ?_ ih
      have hh := hb.law (s+i)
      rw [Nat.add_assoc s i 1,ua i,ub i,ub (i+1),ua (i+1)] at hh
      have hv' : Path (cycle r) v := hv
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (hp i)
        (Nat.mul_pos (hv'.odd i).pos (hv'.odd i).pos))
      linear_combination (norm := ring) hh - g i * g (i+1) * hv'.law i
  have hs (i) : a (s+i) = g 0 * cycle r i ∧ b (s+i) = g 0 * v i := by
    rw [ua,ub,eq]
    exact ⟨rfl,rfl⟩
  exact ⟨s,by unfold s; omega,r,hr,hm,hn,g 0,hp 0,hg 0,fun i => (hs i).1,
    divide_test ha (properties r hr).1 hb ht.1 he (hp 0) hs hv.odd hv.div⟩

/-- This is the full statement with deletion. Its type is the only use
of the upstream conjecture. -/
theorem unrestricted_round_three :
    (type_of% @Erdos282.erdos_282) ↔
    (∀ r < 5, ∀ t : ℝ, Transcendental ℚ t → ¬ Test (cycle r) t) ∧
    (∀ t : ℝ, Transcendental ℚ t → ∀ k : ℕ, 43 ≤ k → k ≤ ⌊t⌋₊ →
      let a := symbols t k
      Word a → (a 0).Coprime (a 1) →
      (∀ T, ∃ i ≥ T, 43 ≤ primitiveSymbol a i) →
      (∀ s p, (∀ i ≥ s, a (i+p) = a i) → 8 ∣ p) → ¬ Test a t) := by
  constructor
  · intro H
    rw [unrestricted] at H
    exact ⟨fun r hr t _ ht => H _ (properties r hr).1 t ((test_iff (properties r hr).1).mp ht),
      fun t _ k _ _ hu _ _ _ ht => H _ hu t ((test_iff hu).mp ht)⟩
  rintro ⟨hs,hl⟩
  apply unrestricted_round_two.mpr
  constructor
  · intro r hr
    rw [← Box42.old hr]
    exact hs r (by omega)
  intro t _ k _ _
  let a := symbols t k
  change Word a → (a 0).Coprime (a 1) →
    (∀ T, ∃ i ≥ T, 36 ≤ primitiveSymbol a i) →
    (∀ s p, (∀ i ≥ s, a (i+p) = a i) → 8 ∣ p) → ¬ Test a t
  intro ha _ _ _ ht
  by_cases h : ∀ T, ∃ i ≥ T, 43 ≤ primitiveSymbol a i
  · obtain ⟨s,_,hk⟩ := h 0
    obtain ⟨u,hu,hc,h0,hn,hv⟩ := restart ha ht s
    let z := wave a s t / ((a s).gcd (a (s+1)):ℝ)
    have hz : Hits u z := (test_iff hu).mp hv
    have he : symbols z (u 0) = u := by
      funext i
      rw [symbols,hz.decode_eq hu]
    have hh := hl z (test_transcendental hu hv) (u 0) (h0.symm ▸ hk) (hz.search_limit hu)
    rw [he] at hh
    refine hh hu hc ?_ (fun _ _ hp => test_period_eight hu hv hp) hv
    intro T
    obtain ⟨j,hj,hj'⟩ := h (s+T)
    exact ⟨j-s,by omega,by rwa [hn,Nat.add_sub_of_le (by omega : s ≤ j)]⟩
  push Not at h
  obtain ⟨T,hT⟩ := h
  obtain ⟨s,_,r,hr,_,_,G,_,_,_,hz⟩ := test_scaled_cycle ha ht (T := T)
    (by decide : 42 ≤ 42) (fun i hi => Nat.le_of_lt_succ (hT i hi))
  exact hs r hr _ (test_transcendental (properties r hr).1 hz) hz

/-- Further restrict the search using both the period and prime restrictions. -/
theorem unrestricted_round_three_support :
    (type_of% @Erdos282.erdos_282) ↔
    (∀ r < 5, ∀ t : ℝ, Transcendental ℚ t → ¬ Test (cycle r) t) ∧
    (∀ t : ℝ, Transcendental ℚ t → ∀ k : ℕ, 43 ≤ k → k ≤ ⌊t⌋₊ →
      let a := symbols t k
      Word a → (a 0).Coprime (a 1) →
      (∀ T, ∃ i ≥ T, 43 ≤ primitiveSymbol a i) →
      (∀ s p, 0 < p → (∀ i ≥ s, a (i+p) = a i) →
        8 ∣ p ∧ ∀ N ≥ s, TwoOddPrimes (primitiveSymbol a) N) → ¬ Test a t) := by
  rw [unrestricted_round_three]
  constructor
  · rintro ⟨hs,hl⟩
    refine ⟨hs,fun t ht k hk hkt ha hc hf hp => hl t ht k hk hkt ha hc hf ?_⟩
    intro s p per
    by_cases h : p = 0
    · simp [h]
    exact (hp s p (Nat.pos_of_ne_zero h) per).1
  · rintro ⟨hs,hl⟩
    exact ⟨hs,fun t ht k hk hkt ha hc hf hp hv =>
      hl t ht k hk hkt ha hc hf (fun s p h per =>
        ⟨hp s p per,test_period_support ha hv h per⟩) hv⟩

end OddGreedy.PowerTest
