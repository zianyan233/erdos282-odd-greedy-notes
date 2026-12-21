import Refine42_8

/-!
# Recover the input of the original Ceiling module

This module supplies `Sieve.collapse` from the single larger certificate.
The old 33-bound refinement is unnecessary.
-/

namespace OddGreedy.Box42

lemma Trace.bounded_cycle {u v d q : ℕ → ℕ} {B : ℕ} (t : Trace u v d q)
    (hb : ∀ i, u i ≤ B) :
    ∃ s r, r < 5 ∧ peak r ≤ B ∧ ∀ i, u (s+i) = cycle r i ∧ q (s+i) = 1 := by
  obtain ⟨s,r,hr,he⟩ := t.exact_cycle
  obtain ⟨i,hi⟩ := (properties r hr).2.2
  exact ⟨s,r,hr,by rw [← hi,← (he i).1]; exact hb _,he⟩

end OddGreedy.Box42

namespace OddGreedy.Sieve

theorem collapse : Collapse := by
  intro u v d q t
  have h : Box42.Trace u v d q :=
    ⟨t.lo,fun i => (t.hi i).trans (by decide),t.step⟩
  obtain ⟨s,r,hr,hp,he⟩ := h.bounded_cycle t.hi
  have hm : Box42.peak r ≤ 16 := by
    unfold Box42.peak at hp ⊢
    split_ifs at hp ⊢ <;> omega
  refine ⟨s,fun i hi => ?_⟩
  have hu := (he (i-s)).1
  rw [Nat.add_sub_of_le hi] at hu
  rw [hu]
  exact ((Box42.properties r hr).2.1 _).trans hm

end OddGreedy.Sieve
