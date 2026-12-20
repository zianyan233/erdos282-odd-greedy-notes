import BurnWide

/-!
# A joint termination criterion without a numerator bound

Only a wide odd-start window has to exhibit a small prime in one
of the neighboring choices. The size threshold depends on the
numerator at the start of the window.
-/

open Finset Filter Erdos282 OddAudit OddSynthesis OddGreedy.Four

namespace OddGreedy.Burn
variable {a b d g : ℕ → ℕ} {n s R : ℕ}

theorem wide_late (h : Trace a b d g) (rise : ∀ j ≥ n, a (j+1) ≤ a j + 3)
    (N : ℕ) : ∃ i ≥ N, Odd (a i) ∧ ¬ ThinAt a i := by
  by_contra! none
  let t := n+3*a 0+31+58*N+42*excessRise a n
  have sparse : wide a t ⊆ range N := by
    intro i hi
    obtain ⟨_,ho,hw⟩ := mem_wide.mp hi
    exact mem_range.mpr (lt_of_not_ge fun hh => hw (none i hh ho))
  have hc := card_le_card sparse
  rw [card_range] at hc
  have flat (j : ℕ) (hj : n ≤ j) : excessRise a j = excessRise a n := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      unfold excessRise at *
      rwa [sum_range_succ,Nat.sub_eq_zero_of_le (rise j hj),add_zero]
  have bd := Four.bound h t
  rw [flat t (by unfold t; omega)] at bd
  unfold t at *
  omega

/-- No fixed finite pool of primes can supply choices arbitrarily
late after the last cancellation. -/
theorem avoid_tail (h : Trace a b d g) (one : ∀ j ≥ n, g j = 1) (S : Finset ℕ) :
    ∃ t ≥ n, ∀ j ≥ t, ∀ p ∈ S, p.Prime → ¬ p ∣ d j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨n,le_rfl,by simp⟩
  | @insert p S _ ih =>
    obtain ⟨t,ht,avoid⟩ := ih
    by_cases hit : ∃ i ≥ t, p.Prime ∧ p ∣ d i
    · obtain ⟨i,hi,pp,pd⟩ := hit
      refine ⟨i+1,by omega,?_⟩
      intro j hj q hq hpr hdiv
      rcases mem_insert.mp hq with rfl|mem
      · exact different h (T := j+1) (fun k hk _ => one k hk) (ht.trans hi) hj
          (by omega) pp pd hdiv rfl
      exact avoid j (by omega) q mem hpr hdiv
    refine ⟨t,ht,?_⟩
    intro j hj q hq hpr hdiv
    rcases mem_insert.mp hq with rfl|mem
    · exact hit ⟨j,hj,hpr,hdiv⟩
    exact avoid j hj q mem hpr hdiv

theorem wide_rough (h : Trace a b d g) (rise : ∀ j ≥ n, a (j+1) ≤ a j + 3)
    (R : ℕ) : ∃ i ≥ n, Odd (a i) ∧ ¬ ThinAt a i ∧ ¬ Nearby a d R i := by
  classical
  by_contra! none
  have bounded : ∃ M, ∃ k ≥ n, ∀ j ≥ k, a j ≤ M := by
    let H := 3*a n + 216 + 54*R
    refine ⟨H,n,le_rfl,fun j hj => le_of_not_gt (fun hh => ?_)⟩
    exact blocked h rise none (M := H) (by unfold H; omega) (by unfold H; omega) ⟨j,hj,hh.le⟩
  let M := Nat.find bounded
  obtain ⟨k,nk,bound⟩ : ∃ k ≥ n, ∀ j ≥ k, a j ≤ M := Nat.find_spec bounded
  obtain ⟨i,hi,ho,hw⟩ := wide_late h rise k
  obtain ⟨_,_,_,_,_,_,hp⟩ := none i (by omega) ho hw
  have large : 216+54*R ≤ M := by have := bound i hi; omega
  have recurs (t) (ht : k ≤ t) : ∃ j ≥ t, M ≤ a j := by
    by_contra! no
    exact Nat.find_min bounded (show M-1 < M by omega)
      ⟨t,by omega,fun j hj => by have := no j hj; omega⟩
  have one (j) (hj : k ≤ j) : g j = 1 := by
    apply unit_cost h
    by_contra! lt
    have := bound j hj
    exact blocked h (n := j+1) (fun u hu => rise u (by omega))
      (fun u hu => none u (by omega)) (by omega) large (recurs _ (by omega))
  obtain ⟨t,ht,avoid⟩ := avoid_tail h one (range (M+1))
  obtain ⟨u,hu,huo,huw⟩ := wide_late h rise (t+R)
  obtain ⟨j,p,hj,_,pp,pd,small⟩ := none u (by omega) huo huw
  have bu := bound u (by omega)
  exact avoid j (by omega) p (mem_range.mpr (by nlinarith)) pp pd

theorem terminates_of_nearby {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ j ≥ n, A x s (j+1) ≤ A x s j + 3)
    (test : ∀ i ≥ n, Odd (A x s i) → ¬ ThinAt (A x s) i →
      Nearby (A x s) (OddProjective.label x s) R i) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨_,h,_⟩ := upstream_rounded hx ho hs bad
  obtain ⟨i,hi,odd,wide,rough⟩ := wide_rough h rise R
  exact rough (test i hi odd wide)

end OddGreedy.Burn
