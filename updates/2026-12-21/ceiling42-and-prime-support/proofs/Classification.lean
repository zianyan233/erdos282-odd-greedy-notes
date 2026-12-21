import Triple

/-!
# The five surviving tails through ceiling 42

Every cycle carries its exact maximum. Restricting that maximum gives
the candidate list for each smaller ceiling as well.
-/

namespace OddGreedy.Box42

set_option maxHeartbeats 0 in
/-- The final graph contains every rotation once with the full 22-step
window. Every vertex has exactly one successor. -/
theorem rotations :
    G22.size = 40 ∧
      (∀ r : Fin 5, ∀ k : Fin 8, ∃ i : Fin 40,
        tags i = 8*r.val+k.val ∧ G22.code i = Sieve.window (cycle r) (fun _ => 1) k 22) ∧
      (∀ i : Fin 40, G22.adj i / 65536 = 1 ∧ G22.adj i % 65536 < 40) ∧
      (∀ i j : Fin 40, i ≠ j → G22.code i ≠ G22.code j) := by decide +kernel

end OddGreedy.Box42

namespace OddGreedy.PowerTest
open Erdos282 Forced Filter Box42

theorem forced_bounded_cycle {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (hf : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0))
    {T B : ℕ} (hB : B ≤ 42) (ht : ∀ i ≥ T, U x i ≤ B) :
    ∃ s ≥ T, ∃ r < 5, peak r ≤ B ∧ (∀ i, U x (s+i) = cycle r i) ∧
      Path (cycle r) (fun i => V x (s+i)) := by
  let L := max 6 T
  have h₆ (i) : 6 ≤ L+i := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have he (i : ℕ) : ∃ d q, Step (U x (L+i)) (V x (L+i)) (U x (L+(i+1)))
      (V x (L+(i+1))) d q := (tail_info (ready_inf hx ho hf (h₆ i))).2.2
  choose d q hd using he
  have hh : Box42.Trace (fun i => U x (L+i)) (fun i => V x (L+i)) d q :=
    ⟨fun i => two_inf hx ho hf (h₆ i),
      fun i => (ht _ ((le_max_right _ _).trans (Nat.le_add_right _ _))).trans hB,hd⟩
  obtain ⟨k,r,hr,hp,hw⟩ := hh.bounded_cycle (B := B)
    (fun i => ht _ ((le_max_right _ _).trans (Nat.le_add_right _ _)))
  let v i := V x (L+k+i)
  have hs (i) : Step (cycle r i) (v i) (cycle r (i+1)) (v (i+1)) (d (k+i)) 1 := by
    have h := hd (k+i)
    rw [Nat.add_assoc k,(hw i).1,(hw (i+1)).1,(hw i).2] at h
    unfold v
    rw [Nat.add_assoc L,Nat.add_assoc L]
    exact h
  refine ⟨L+k,by unfold L; omega,r,hr,hp,fun i => by rw [Nat.add_assoc]; exact (hw i).1,?_⟩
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

theorem forced_forty_two {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (hf : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0))
    {T : ℕ} (ht : ∀ i ≥ T, U x i ≤ 42) :
    ∃ s ≥ T, ∃ r < 5, (∀ i, U x (s+i) = cycle r i) ∧
      Path (cycle r) (fun i => V x (s+i)) := by
  obtain ⟨s,hs,r,hr,_,h⟩ := forced_bounded_cycle hx ho hf le_rfl ht
  exact ⟨s,hs,r,hr,h⟩

def TerminatesThrough (B : ℕ) : Prop :=
  ∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → Odd x.den → (∃ T, ∀ i ≥ T, U x i ≤ B) →
    greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0

theorem classified_explicit {B : ℕ} (hi : B ≤ 42) :
    TerminatesThrough B ↔ ∀ r < 5, peak r ≤ B → ∀ t : ℝ, ¬ Test (cycle r) t := by
  constructor
  · intro H r hr hB t ht
    obtain ⟨ha,cap,_⟩ := properties r hr
    obtain ⟨b,hc⟩ := Hits.chain ha ((test_iff ha).mp ht)
    apply hc.failure ha
    refine H (hc.state_bounds ha 0).1 (hc.state_bounds ha 0).2.1 ⟨0,?_⟩
    intro i _
    unfold U
    rw [hc.initial ha]
    exact (hc.state_bounds ha _).2.2.trans ((cap _).trans hB)
  · rintro H x hx ho ⟨T,hT⟩
    by_contra hf
    obtain ⟨s,_,r,hr,hB,_,hp⟩ := forced_bounded_cycle hx ho hf hi hT
    have hw := (properties r hr).1
    obtain ⟨m,hm,he⟩ := hp.enter hw
    have hc := hp.shift hw hm he
    rw [show (fun i => cycle r (8*m+i)) = cycle r from funext (Box42.phase r m)] at hc
    obtain ⟨t,ht⟩ := hc.hits hw
    exact H r hr hB t ((test_iff hw).mpr ht)

theorem classified_transcendental {B : ℕ} (hi : B ≤ 42) :
    TerminatesThrough B ↔
      ∀ r < 5, peak r ≤ B → ∀ t : ℝ, Transcendental ℚ t → ¬ Test (cycle r) t := by
  rw [classified_explicit hi]
  exact ⟨fun h r hr hb t _ => h r hr hb t,
    fun h r hr hb t ht => h r hr hb t (test_transcendental (properties r hr).1 ht) ht⟩

theorem thirty_six_transcendental :
    TerminatesThrough 36 ↔
      ∀ r < 3, ∀ t : ℝ, Transcendental ℚ t → ¬ Test (Wide.cycle r) t := by
  rw [classified_transcendental (by decide : 36 ≤ 42)]
  constructor
  · intro h r hr
    rw [← Box42.old hr]
    exact h r (by omega) (by unfold peak; split_ifs <;> omega)
  · intro h r _ hb
    have hr : r < 3 := by unfold peak at hb; split_ifs at hb <;> omega
    rw [Box42.old hr]
    exact h _ hr

theorem four_transcendental {B : ℕ} (lo : 37 ≤ B) (hi : B ≤ 39) :
    TerminatesThrough B ↔
      ∀ r < 4, ∀ t : ℝ, Transcendental ℚ t → ¬ Test (cycle r) t := by
  rw [classified_transcendental (show B ≤ 42 by omega)]
  constructor
  · intro h r hr
    exact h r (by omega) (by unfold peak; split_ifs <;> omega)
  · intro h r _ hb
    exact h r (by unfold peak at hb; split_ifs at hb <;> omega)

theorem five_transcendental {B : ℕ} (lo : 40 ≤ B) (hi : B ≤ 42) :
    TerminatesThrough B ↔
      ∀ r < 5, ∀ t : ℝ, Transcendental ℚ t → ¬ Test (cycle r) t := by
  rw [classified_transcendental hi]
  exact ⟨fun h r hr => h r hr (by unfold peak; split_ifs <;> omega),
    fun h r hr _ => h r hr⟩

theorem forty_two_transcendental :
    (∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → Odd x.den → (∃ T, ∀ i ≥ T, U x i ≤ 42) →
      greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0) ↔
        ∀ r < 5, ∀ t : ℝ, Transcendental ℚ t → ¬ Test (cycle r) t :=
  five_transcendental (by decide : 40 ≤ 42) le_rfl

end OddGreedy.PowerTest
