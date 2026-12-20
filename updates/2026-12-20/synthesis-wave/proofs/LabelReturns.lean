import Synthesis

/-!
# Deep one-step returns from aggregate factor counts of the labels

Each label with one distinct prime costs one. Each distinct prime after the
second earns one. If the net cost is at most one per thirty steps on cofinal
prefixes, unbounded growth with rises at most three would force one-step
returns below the fifth root by arbitrarily large factors.
-/

namespace OddSynthesis

open OddAudit OddBudget OddProjective OddGreedy.Pressure OddGreedy.Forced
open Erdos282 Filter Finset

variable {x : ℚ} {s n T C : ℕ}

private lemma height_bound {a : ℕ → ℕ} (hr : ∀ j, a (j+1) ≤ a j + 3)
    (hn : 4000 ≤ n/1000) (ha : a 0 ≤ n/1000) : a n ≤ (n/1000)^2 := by
  have aux (j : ℕ) : a j ≤ a 0 + 3*j := by
    induction j with
    | zero => simp
    | succ j ih => have := hr j; omega
  have := aux n
  have := Nat.mul_le_mul_left (n/1000) hn
  rw [sq]
  omega

theorem many_fifths (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (bad : ¬ (greedyUnitFractionRem {i | Odd i} x =ᶠ[atTop] 0))
    (rise : ∀ j, A x s (j+1) ≤ A x s j + 3)
    (hC : 0 < C) (hn : 4000 ≤ n/1000) (ha : A x s 0 ≤ n/1000)
    (hb : (B x s 0 + 1)*(128*C) ≤ n/1000)
    (few : 30*powers (label x s) n ≤ n + 30*surplus (label x s) n)
    (time : n ≤ T) (high : A x s n + 3 * B x s n ≤ A x s T) :
    n ≤ 1000*(drops (A x s) n T (n/1000) C 4 1).card := by
  have scale : C*2^(4+1)*4^4 ≤ (128*C)^(2*1) := by
    rw [mul_pow,mul_assoc,mul_comm C]
    exact Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) C)
  have hc := coupled (n := n) (m := 12) (l := 7) (k := n/7+1) (v := 4) (r := 1)
    hx ho hs bad (fun j _ _ => rise j) time high (by omega) (height_bound rise hn ha)
    hb (by decide) (by decide) hC (by positivity) scale (by decide) (by omega)
  rw [excess_zero rise] at hc
  omega

private lemma bad_of_growth (grow : ∀ N H, ∃ j ≥ N, H ≤ A x s j) :
    ¬ (greedyUnitFractionRem {i | Odd i} x =ᶠ[atTop] 0) := by
  intro hz
  obtain ⟨k,hk⟩ := eventually_atTop.mp hz
  obtain ⟨j,hj,hp⟩ := grow k 1
  have he : greedyUnitFractionRem {i | Odd i} x (s+j) = 0 := hk (s+j) (by omega)
  simp [A,U,num,he] at hp

/-- A cofinal frequency hypothesis involving the labels alone. -/
theorem fifth_returns (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ j, A x s (j+1) ≤ A x s j + 3)
    (grow : ∀ N H, ∃ j ≥ N, H ≤ A x s j)
    (few : ∀ N, ∃ n ≥ N, 30*powers (label x s) n ≤ n + 30*surplus (label x s) n)
    (hC : 0 < C) (N : ℕ) :
    ∃ j ≥ N, N < A x s j ∧ C*A x s (j+1)^5 < A x s j := by
  obtain ⟨n,hn,hf⟩ := few (1000*(N+4000+A x s 0+(B x s 0+1)*(128*C)))
  obtain ⟨T,ht,hh⟩ := grow n (A x s n + 3*B x s n)
  have hp := many_fifths hx ho hs (bad_of_growth grow) rise hC
    (by omega) (by omega) (by omega) hf ht hh
  have hpos : 0 < (drops (A x s) n T (n/1000) C 4 1).card := by omega
  obtain ⟨j,hj⟩ := card_pos.mp hpos
  obtain ⟨hi,hl,hret⟩ := mem_filter.mp hj
  have := (mem_Ico.mp hi).1
  have hnn : N ≤ n/1000 := by omega
  exact ⟨j,by omega,(hnn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans_lt hl,
    by simpa using hret⟩

/-- A uniform additive-rise cap plus the given lower bound at high inputs
allows arbitrarily large downward steps. No ceiling is required a priori. -/
theorem bounded_of_few_powers (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ j, A x s (j+1) ≤ A x s j + 3)
    (few : ∀ N, ∃ n ≥ N, 30*powers (label x s) n ≤ n + 30*surplus (label x s) n)
    (hC : 0 < C) (N : ℕ)
    (low : ∀ j ≥ N, N < A x s j → A x s j ≤ C*A x s (j+1)^5) :
    ∃ H, ∀ i, A x s i ≤ H := by
  have h : ¬ (∀ N H, ∃ j ≥ N, H ≤ A x s j) := by
    intro grow
    obtain ⟨j,hj,hi,ht⟩ := fifth_returns hx ho hs rise grow few hC N
    exact ht.not_ge (low j hj hi)
  push Not at h
  obtain ⟨k,K,hk⟩ := h
  refine ⟨K + ∑ j ∈ range k, A x s j,fun i => ?_⟩
  rcases lt_or_ge i k with hi|hi
  · exact le_trans (single_le_sum (f := A x s) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi))
      (Nat.le_add_left _ _)
  · exact (hk i hi).le.trans (Nat.le_add_right _ _)

#print axioms many_fifths
#print axioms fifth_returns
#print axioms bounded_of_few_powers
end OddSynthesis
