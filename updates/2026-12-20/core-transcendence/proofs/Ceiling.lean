import Certificate6

/-!
# The ceiling 33 reduction for the recursion with deleted denominators
-/

namespace OddGreedy.Sieve
open Forced

/-- Every infinite trace in the box eventually follows the exact eight
symbols, with cancellation factor one at every step of that tail. -/
theorem Trace.exact_cycle {u v d q : ℕ → ℕ} (h : Trace u v d q) :
    ∃ s, ∀ i, u (s+i) = word i ∧ q (s+i) = 1 := by
  classical
  obtain ⟨N,hN⟩ := collapse h
  have hex : ∃ a, ∃ i ≥ N, u i = a := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨j,hj,he⟩ := Nat.find_spec hex
  have hl : u j ≤ u (j+1) := by
    rw [he]
    exact Nat.find_min' hex ⟨j+1,by omega,rfl⟩
  have big (i) (hd : d i ≠ 1) : u i < v i ∧ u (i+1) < v (i+1) := by
    have t := h.step i
    have hn := Nat.odd_iff.mp t.on'
    have ho := Nat.mul_le_mul_left (u i) (show 3 ≤ d i by omega)
    have hx := t.eq
    have hy := t.gap
    have hu : u i < v i := by omega
    refine ⟨hu, Nat.lt_of_mul_lt_mul_left (a := q i) ?_⟩
    rw [← t.eq']
    exact lt_of_lt_of_le (show q i * u (i+1) < v i * 3 by omega)
      (Nat.mul_le_mul_left _ (by omega))
  have hp (i) : u (j+i) < v (j+i) := by
    induction i with
    | zero =>
      refine (big j ?_).1
      intro hd
      have hs := (h.step j).eq
      rw [hd,mul_one] at hs
      have ha := Nat.le_mul_of_pos_left (u (j+1)) (h.step j).odd.1.pos
      have hb := (h.step j).ob.pos
      omega
    | succ i ih =>
      refine (big (j+i) ?_).2
      intro hd
      have hs := (h.step (j+i)).eq
      rw [hd,mul_one] at hs
      omega
  have hr : Run (fun i => u (j+i)) (fun i => v (j+i))
      (fun i => d (j+i)) (fun i => q (j+i)) :=
    ⟨fun i => h.lo _,fun i => Nat.lt_succ_of_le (hN _ (by omega)),hp,fun i => h.step _⟩
  obtain ⟨k,_,_,hk⟩ := hr.tail
  exact ⟨j+k,fun i => by rw [Nat.add_assoc]; exact hk i⟩

end OddGreedy.Sieve

namespace OddGreedy.PowerTest
open Forced Sieve Erdos282 Filter

theorem forced_thirty_three {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (hf : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0))
    {T : ℕ} (ht : ∀ i ≥ T, U x i ≤ 33) :
    ∃ s, T ≤ s ∧ Tail (fun i => U x (s+i)) (fun i => V x (s+i)) := by
  obtain ⟨N,hN⟩ := lower_ceiling collapse hx ho hf ht
  obtain ⟨s,hs,_,he⟩ := forced_word hx ho hf (T := max T N) (fun i hi => hN i (by omega))
  exact ⟨s,by omega,he⟩

theorem ceiling_explicit {B : ℕ} (lo : 16 ≤ B) (hi : B ≤ 33) :
    (∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → Odd x.den → (∃ T, ∀ i ≥ T, U x i ≤ B) →
      greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0) ↔ ∀ t : ℝ, ¬ Test word t := by
  rw [← sixteen_explicit]
  constructor
  · rintro H x hx ho ⟨T,hT⟩
    exact H hx ho ⟨T, fun i hi => (hT i hi).trans lo⟩
  · rintro H x hx ho ⟨T,hT⟩
    by_contra hf
    exact hf (H hx ho (lower_ceiling collapse hx ho hf (T := T) (fun i h => (hT i h).trans hi)))

theorem thirty_one_explicit :
    (∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → Odd x.den → (∃ T, ∀ i ≥ T, U x i ≤ 31) →
      greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0) ↔ ∀ t : ℝ, ¬ Test word t :=
  ceiling_explicit (by decide) (by decide)

theorem thirty_three_explicit :
    (∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → Odd x.den → (∃ T, ∀ i ≥ T, U x i ≤ 33) →
      greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0) ↔ ∀ t : ℝ, ¬ Test word t :=
  ceiling_explicit (by decide) (by decide)

end OddGreedy.PowerTest
