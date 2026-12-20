import Pass6
import Exclusion
import Global

/-!
# Exact ceiling 34 and 35 and a global reduction

There are three possible tails up to rotation. Restarting at a complete
turn gives an independent test on the corresponding word.
-/

namespace OddGreedy.Wide

set_option maxHeartbeats 0 in
/-- The final graph contains every rotation once with the full 22-step
window. Every vertex has exactly one successor. -/
theorem rotations :
    G22.size = 24 ∧
      (∀ r : Fin 3, ∀ k : Fin 8, ∃ i : Fin 24,
        tags i = 8*r.val+k.val ∧ G22.code i = Sieve.window (cycle r) (fun _ => 1) k 22) ∧
      (∀ i : Fin 24, G22.adj i / 65536 = 1 ∧ G22.adj i % 65536 < 24) ∧
      (∀ i j : Fin 24, i ≠ j → G22.code i ≠ G22.code j) := by decide +kernel

end OddGreedy.Wide

namespace OddGreedy.PowerTest
open Erdos282 Forced Filter Wide

theorem forced_thirty_five {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (hf : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0))
    {T : ℕ} (ht : ∀ i ≥ T, U x i ≤ 35) :
    ∃ s ≥ T, ∃ r < 3, (∀ i, U x (s+i) = cycle r i) ∧
      Path (cycle r) (fun i => V x (s+i)) := by
  let L := max 6 T
  have h₆ (i) : 6 ≤ L+i := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have he (i : ℕ) : ∃ d q, Step (U x (L+i)) (V x (L+i)) (U x (L+(i+1)))
      (V x (L+(i+1))) d q := (tail_info (ready_inf hx ho hf (h₆ i))).2.2
  choose d q hd using he
  have hh : Wide.Trace (fun i => U x (L+i)) (fun i => V x (L+i)) d q :=
    ⟨fun i => two_inf hx ho hf (h₆ i),
      fun i => ht _ ((le_max_right _ _).trans (Nat.le_add_right _ _)),hd⟩
  obtain ⟨k,r,hr,hw⟩ := hh.exact_cycle
  let v i := V x (L+k+i)
  have hs (i) : Step (cycle r i) (v i) (cycle r (i+1)) (v (i+1)) (d (k+i)) 1 := by
    have h := hd (k+i)
    rw [Nat.add_assoc k,(hw i).1,(hw (i+1)).1,(hw i).2] at h
    unfold v
    rw [Nat.add_assoc L,Nat.add_assoc L]
    exact h
  refine ⟨L+k,by unfold L; omega,r,hr,fun i => by rw [Nat.add_assoc]; exact (hw i).1,?_⟩
  have eq (i) : cycle r i * d (k+i) = v i + cycle r (i+1) := by
    simpa only [one_mul] using (hs i).eq
  refine ⟨?_,fun i => (hs i).ob,fun i => ⟨_,(eq i).symm⟩,?_⟩
  · intro i
    rw [← (hw i).1,Nat.add_assoc L]
    exact (tail_info (ready_inf hx ho hf (h₆ (k+i)))).2.1
  · intro i
    change cycle r i * v (i+1) = v i * (v i + cycle r (i+1))
    have hv : v (i+1) = v i * d (k+i) := by simpa using (hs i).eq'.symm
    rw [← eq,hv]
    ring

theorem forced_thirty_four {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (hf : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0))
    {T : ℕ} (ht : ∀ i ≥ T, U x i ≤ 34) :
    ∃ s ≥ T, ∃ r < 3, (∀ i, U x (s+i) = cycle r i) ∧
      Path (cycle r) (fun i => V x (s+i)) :=
  forced_thirty_five hx ho hf (fun i hi => (ht i hi).trans (by decide))

theorem test_cycle_transcendental {r : ℕ} (hr : r < 3) {t : ℝ} (ht : Test (cycle r) t) :
    Transcendental ℚ t := test_transcendental (properties r hr).1 ht

theorem three_explicit {B : ℕ} (lo : 34 ≤ B) (hi : B ≤ 35) :
    (∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → Odd x.den → (∃ T, ∀ i ≥ T, U x i ≤ B) →
      greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0) ↔
        ∀ r < 3, ∀ t : ℝ, ¬ Test (cycle r) t := by
  constructor
  · intro H r hr t ht
    obtain ⟨ha,cap⟩ := properties r hr
    obtain ⟨b,hc⟩ := Hits.chain ha ((test_iff ha).mp ht)
    apply hc.failure ha
    refine H (hc.state_bounds ha 0).1 (hc.state_bounds ha 0).2.1 ⟨0,?_⟩
    intro i _
    unfold U
    rw [hc.initial ha]
    exact (hc.state_bounds ha _).2.2.trans ((cap _).trans lo)
  · rintro H x hx ho ⟨T,hT⟩
    by_contra hf
    obtain ⟨s,_,r,hr,_,hp⟩ := forced_thirty_five hx ho hf (T := T) (fun i h => (hT i h).trans hi)
    have hw := (properties r hr).1
    obtain ⟨m,hm,he⟩ := hp.enter hw
    have hc := hp.shift hw hm he
    rw [show (fun i => cycle r (8*m+i)) = cycle r from funext (Wide.phase r m)] at hc
    obtain ⟨t,ht⟩ := hc.hits hw
    exact H r hr t ((test_iff hw).mpr ht)

theorem three_transcendental {B : ℕ} (lo : 34 ≤ B) (hi : B ≤ 35) :
    (∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → Odd x.den → (∃ T, ∀ i ≥ T, U x i ≤ B) →
      greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0) ↔
        ∀ r < 3, ∀ t : ℝ, Transcendental ℚ t → ¬ Test (cycle r) t := by
  rw [three_explicit lo hi]
  exact ⟨fun h r hr t _ => h r hr t,
    fun h r hr t ht => h r hr t (test_cycle_transcendental hr ht) ht⟩

theorem thirty_four_transcendental :
    (∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → Odd x.den → (∃ T, ∀ i ≥ T, U x i ≤ 34) →
      greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0) ↔
        ∀ r < 3, ∀ t : ℝ, Transcendental ℚ t → ¬ Test (cycle r) t :=
  three_transcendental (by decide) (by decide)

theorem thirty_five_transcendental :
    (∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → Odd x.den → (∃ T, ∀ i ≥ T, U x i ≤ 35) →
      greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0) ↔
        ∀ r < 3, ∀ t : ℝ, Transcendental ℚ t → ¬ Test (cycle r) t :=
  three_transcendental (by decide) (by decide)

/-- Split the full assertion at the new ceiling. All searches now use
transcendental parameters. -/
theorem unrestricted_round_two :
    (type_of% @Erdos282.erdos_282) ↔
    (∀ r < 3, ∀ t : ℝ, Transcendental ℚ t → ¬ Test (cycle r) t) ∧
    (∀ t : ℝ, Transcendental ℚ t → ∀ k : ℕ, 36 ≤ k → k ≤ ⌊t⌋₊ →
      let a := symbols t k
      Word a → (a 0).Coprime (a 1) →
      (∀ T, ∃ i ≥ T, 36 ≤ primitiveSymbol a i) →
      (∀ s p, (∀ i ≥ s, a (i+p) = a i) → 8 ∣ p) → ¬ Test a t) := by
  rw [unrestricted]
  constructor
  · intro H
    exact ⟨fun r hr t _ ht => H _ (properties r hr).1 t ((test_iff (properties r hr).1).mp ht),
      fun t _ k _ _ hu _ _ _ ht => H _ hu t ((test_iff hu).mp ht)⟩
  rintro ⟨hs,hl⟩ a ha t hh
  have ht := (test_iff ha).mpr hh
  by_cases h : ∀ T, ∃ i ≥ T, 36 ≤ primitiveSymbol a i
  · obtain ⟨s,_,hk⟩ := h 0
    obtain ⟨u,hu,hc,h0,hn,hv⟩ := restart ha ht s
    let r := wave a s t / ((a s).gcd (a (s+1)):ℝ)
    have hr : Hits u r := (test_iff hu).mp hv
    have he : symbols r (u 0) = u := by
      funext i
      rw [symbols,hr.decode_eq hu]
    have hh' := hl r (test_transcendental hu hv) (u 0) (h0.symm ▸ hk) (hr.search_limit hu)
    rw [he] at hh'
    refine hh' hu hc ?_ (fun _ _ hp => test_period_eight hu hv hp) hv
    intro T
    obtain ⟨j,hj,hj'⟩ := h (s+T)
    exact ⟨j-s,by omega,by rwa [hn,Nat.add_sub_of_le (by omega : s ≤ j)]⟩
  push Not at h
  obtain ⟨T,hT⟩ := h
  obtain ⟨b,hb⟩ := hh.chain ha
  obtain ⟨hx,ho,_⟩ := hb.state_bounds ha 0
  apply hb.failure ha
  refine thirty_five_transcendental.mpr hs hx ho ⟨T,fun i hi => ?_⟩
  unfold U
  rw [hb.initial ha]
  obtain ⟨_,_,_,_,_,eq⟩ := hb.common ha (i+1)
  rw [← eq]
  exact Nat.le_of_lt_succ (hT _ (by omega : T ≤ i+1))

end OddGreedy.PowerTest
