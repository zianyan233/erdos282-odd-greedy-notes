import FourWindow
import IntersectionBranch
import IntersectionDecode
import LabelReturns
import PincerHybrid
import PincerPowers
import PressureChoices
import PressureFirst
import PressureReturns
import ReciprocalDensity
import RichRuns

/-!
# Joint prefix and crossing tests

Import all synthesis modules together. The support at the cut is bounded
in three ways. The last two depend on distinct subsequent split choices,
one without any restriction on the size of the drop and one which counts
only specific fifth-root drops. Use the best of all three in both prefix
estimates, on the same actual trajectory.
-/

open Filter Finset Erdos282 OddAudit OddSynthesis
open OddGreedy.Pressure
open OddGreedy.Source.Pincer (actual labels cancelled extra terminate_of_extra)

namespace OddGreedy.Unified

variable {x : ℚ} {n T C L Y t : ℕ}

/-- Only drops carrying the indicated old prime and label pattern count. -/
noncomputable def marked (x : ℚ) (n T L C : ℕ) : Finset ℕ := by
  classical
  exact (Ico n T).filter (fun j => ∃ p, SplitAt x n T L C 4 1 p j)

noncomputable def cap (x : ℚ) (n T L C : ℕ) : ℕ :=
  min (B x 8 n).primeFactors.card (min
    (T + powers (labels x) n + Nat.log 2 (A x 8 n) + 2 - (n + powers (labels x) T))
    (L + 53*(n/31+1) + (marked x n T L C).card))

theorem cap_eq (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (rise : ∀ j, n ≤ j → j < T → A x 8 (j+1) ≤ A x 8 j + 3)
    (late : A x 8 0 + 5 ≤ n)
    (time : n ≤ T) (high : A x 8 n + 3*B x 8 n ≤ A x 8 T)
    (hC : 0 < C) (ha : A x 8 n ≤ L^2) (base : (B x 8 0 + 1)*(128*C) ≤ L) :
    cap x n T L C = (B x 8 n).primeFactors.card := by
  classical
  unfold cap
  apply min_eq_left
  apply le_min
  · obtain ⟨_,h,_⟩ := upstream_rounded hx ho (by decide : 6 ≤ 8) bad
    obtain ⟨_,hd,_,_⟩ := actual hx ho bad
    change Trace (A x 8) (B x 8) (labels x) _ at h
    have := power_interval h hd late rise time high
    omega
  · have scale : C*2^(4+1)*4^4 ≤ (128*C)^(2*1) := by
      rw [mul_pow,mul_assoc,mul_comm C]
      exact Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) C)
    have low := Nat.le_mul_of_pos_left (128*C) (show 0 < B x 8 0 + 1 by omega)
    obtain ⟨U,f,hc,inj,hm⟩ := upstream_matching (m := 53) (l := 31) (k := n/31+1)
      (r := 1) (v := 4) hx ho bad rise late time high (by omega) ha base (by decide)
      (by decide) hC (by positivity) scale (by decide) (by omega)
    apply hc.trans
    apply Nat.add_le_add_left
    apply card_le_card_of_injOn f _ inj
    intro p hp
    have ht := hm p hp
    exact mem_filter.mpr ⟨(mem_filter.mp ht.2.2.1).1,p,ht⟩

/-- Three necessary inequalities. The two label tests use the smaller
of the actual support and both later counts. -/
def Tests (x : ℚ) (n T L C Y t : ℕ) : Prop :=
  n ≤ 3*A x 8 0 + 30 + 58*(Four.wide (A x 8) n).card + 42*excessRise (A x 8) n ∧
  21*n + 12*((B x 8 0).primeFactors.card + surplus (labels x) n) + A x 8 n ≤
    12*(cap x n T L C + powers (labels x) n) + A x 8 0 + 3*excessRise (A x 8) n + 12 ∧
  n + extra (labels x) n Y (cancelled x n) ≤
    cap x n T L C + Nat.log Y (cancelled x n) + (t+1)

theorem terminate (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (rise : ∀ j, n ≤ j → j < T → A x 8 (j+1) ≤ A x 8 j + 3)
    (late : A x 8 0 + 5 ≤ n)
    (time : n ≤ T) (high : A x 8 n + 3*B x 8 n ≤ A x 8 T)
    (hC : 0 < C) (ha : A x 8 n ≤ L^2) (base : (B x 8 0 + 1)*(128*C) ≤ L)
    (hy : 1 < Y) (ht : cancelled x n ≤ 2^(2^t))
    (fails : ¬ Tests x n T L C Y t) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  by_contra bad
  apply fails
  unfold Tests
  rw [cap_eq hx ho bad rise late time high hC ha base]
  obtain ⟨_,h,_⟩ := upstream_rounded hx ho (by decide : 6 ≤ 8) bad
  exact ⟨Four.bound h n,power_pressure h n,le_of_not_gt
    (fun hgt => bad (terminate_of_extra hx ho hy ht hgt))⟩


/-- At most one net prime-power exception per 25 choices forces
distinct split fifth-root returns. -/
theorem many_marked (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (rise : ∀ j, n ≤ j → j < T → A x 8 (j+1) ≤ A x 8 j + 3)
    (time : n ≤ T) (high : A x 8 n + 3*B x 8 n ≤ A x 8 T)
    (hC : 0 < C) (large : 40000 ≤ n/10000) (ha : A x 8 0 ≤ n/10000)
    (base : (B x 8 0 + 1)*(128*C) ≤ n/10000)
    (excess : excessRise (A x 8) n ≤ n/10000)
    (few : 25*powers (labels x) n ≤ n + 25*surplus (labels x) n) :
    n ≤ 10000*(marked x n T (n/10000) C).card := by
  have cum (j : ℕ) : A x 8 j ≤ A x 8 0 + 3*j + excessRise (A x 8) j := by
    induction j with
    | zero => omega
    | succ j ih =>
      unfold excessRise at ih ⊢
      rw [sum_range_succ]
      omega
  have cut : A x 8 n ≤ (n/10000)^2 := by
    have := cum n
    have := Nat.mul_le_mul_left (n/10000) large
    rw [sq]
    omega
  have hc := cap_eq hx ho bad rise (by omega) time high hC cut base
  unfold cap at hc
  obtain ⟨g,h,_⟩ := upstream_rounded hx ho (by decide : 6 ≤ 8) bad
  change Trace (A x 8) (B x 8) (labels x) g at h
  have := power_pressure h n
  omega

/-- The fifth-root lower floor only has to hold on split choices
with a large prime to exponent one below the square root of the input. -/
theorem bounded_of_quota (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (N : ℕ) (rise : ∀ j ≥ N, A x 8 (j+1) ≤ A x 8 j + 3)
    (few : ∀ K, ∃ n ≥ K, 25*powers (labels x) n ≤ n + 25*surplus (labels x) n)
    (hC : 0 < C)
    (floor : ∀ j ≥ N, ∀ p ≥ N, p.Prime → SimplePart (A x 8) (labels x) j p →
      A x 8 j ≤ C*A x 8 (j+1)^5) :
    ∃ H, ∀ i, A x 8 i ≤ H := by
  classical
  have h : ¬ (∀ N H, ∃ j ≥ N, H ≤ A x 8 j) := by
    intro grow
    have bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0) := by
      intro hz
      obtain ⟨k,hk⟩ := eventually_atTop.mp hz
      obtain ⟨j,hj,hp⟩ := grow k 1
      have he : greedyUnitFractionRem {i | Odd i} x (8+j) = 0 := hk (8+j) (by omega)
      simp [A,Forced.U,Forced.num,he] at hp
    obtain ⟨n,hn,hf⟩ := few (10000*(N+40000+A x 8 0+(B x 8 0 + 1)*(128*C)+excessRise (A x 8) N))
    have eq (j : ℕ) (hj : N ≤ j) : excessRise (A x 8) j = excessRise (A x 8) N := by
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih =>
        unfold excessRise at ih ⊢
        rw [sum_range_succ,Nat.sub_eq_zero_of_le (rise j hj),add_zero,ih]
    have hR := eq n (by omega)
    obtain ⟨T,ht,hh⟩ := grow n (A x 8 n + 3*B x 8 n)
    have hc := many_marked hx ho bad (fun j hj _ => rise j (by omega)) ht hh hC
      (by omega) (by omega) (by omega) (by omega) hf
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (marked x n T (n/10000) C).card by omega)
    obtain ⟨ht,p,hp',hl,hm,hs,_⟩ := mem_filter.mp hj
    have hj' := (mem_Ico.mp ht).1
    have ht' := (mem_filter.mp hm).2.2
    rw [pow_one] at ht'
    exact ht'.not_ge (floor j (by omega) p (by omega) (Nat.prime_of_mem_primeFactors hp') hs)
  push Not at h
  obtain ⟨k,K,hk⟩ := h
  refine ⟨K + ∑ j ∈ range k, A x 8 j,fun i => ?_⟩
  rcases lt_or_ge i k with hi|hi
  · exact le_trans (single_le_sum (f := A x 8) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi))
      (Nat.le_add_left _ _)
  · exact (hk i hi).le.trans (Nat.le_add_right _ _)

/-- Total weighted repeats of trial prime divisors, for a set chosen
separately at each horizon. -/
def repeats (d : ℕ → ℕ) (n : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ p ∈ S, Nat.log 3 p * ((Source.occurrences d n p).card - 1)

/-- The trial-divisor hits on the actual sequence cannot be estimated
as for independent odd integers, even for a few fixed primes. -/
theorem sieve_bound (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (n : ℕ) (S : Finset ℕ) (primes : ∀ p ∈ S, p.Prime) :
    repeats (labels x) n S ≤ Nat.log 3 (2^n*A x 8 0) ∧
    12*repeats (labels x) n S + A x 8 n ≤
      3*n + A x 8 0 + 3*excessRise (A x 8) n + 12 := by
  obtain ⟨g,h,_⟩ := upstream_rounded hx ho (by decide : 6 ≤ 8) bad
  change Trace (A x 8) (B x 8) (labels x) g at h
  have ps := prefixTrace h n
  have hb : repeats (labels x) n S ≤
      ∑ p ∈ S, Nat.log 3 p * (Source.cost g n).factorization p := by
    apply sum_le_sum
    intro p hp
    have := ps.multiplicity (primes p hp)
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨hb.trans ((Source.round_prime_logs S ps.cost_pos).trans
    (Nat.log_mono_right ps.cost_le)),?_⟩
  have hr : repeats (labels x) n S ≤ rounded g n := by
    apply hb.trans
    calc
      _ = ∑ i ∈ range n, ∑ p ∈ S, Nat.log 3 p * (g i).factorization p := by
        rw [sum_comm (s := range n)]
        apply sum_congr rfl
        intro p _
        rw [Source.cost,Nat.factorization_prod_apply (fun i hi => (h.gpos i).ne'),Finset.mul_sum]
      _ ≤ _ := sum_le_sum fun i _ => Source.round_prime_logs S (h.gpos i)
  have := rounded_bound h n
  omega

#print axioms sieve_bound
#print axioms many_marked
#print axioms bounded_of_quota
#print axioms cap_eq
#print axioms terminate
end OddGreedy.Unified
