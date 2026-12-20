import Rounded
import R3Reciprocity

/-!
# A density criterion using quadratic reciprocity at distant centers

A complete family of reciprocal obstructions forces an entire side to pay a
unit of rounded cancellation at each of its two-step windows. Distinct
windows on one side are required to be disjoint in edges. The two sides
can overlap freely. No bound on the number of numerator primes is imposed.
-/

namespace OddSynthesis
open OddAudit OddGreedy.R3 Erdos282 Filter Finset

/-- A set of disjoint two-edge windows within the prefix of n steps. -/
def Windows (n : ℕ) (I : Finset ℕ) : Prop :=
  ∀ i ∈ I, i+1 < n ∧ i+1 ∉ I

/-- Every prime in the two flanks of the first window divides the second
center. This condition is directional. -/
def Absorbs (a : ℕ → ℕ) (i j : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ a i * a (i+2) → p ∣ a (j+1)

def Clean (g : ℕ → ℕ) (i : ℕ) : Prop := g i = 1 ∧ g (i+1) = 1

variable {a b d g : ℕ → ℕ} {i j n : ℕ} {I J : Finset ℕ}

theorem clean_congruence (h : Trace a b d g) (hi : Clean g i) :
    ∃ d : ℕ, Odd d ∧ 2*a (i+1) ∣ a i*d^2 + a (i+2) := by
  have hd := step_div h i
  rw [hi.1,hi.2,mul_one,mul_one,one_mul] at hd
  exact ⟨d i,(h.step i).on',hd⟩

theorem conflict (h : Trace a b d g) (h₄ : 4 ∣ a (i+1))
    (h₁ : Absorbs a i j) (h₂ : Absorbs a j i)
    (hi : Clean g i) (hj : Clean g j) : False :=
  Pair.no_mutual_support
    (pair_of_steps (h.step i) (h.step (i+1)))
    (pair_of_steps (h.step j) (h.step (j+1)))
    h₄ (Nat.mul_pos (h.apos _) (h.apos _))
    (clean_congruence h hi) (clean_congruence h hj) h₂ h₁

private lemma charge {x : ℕ} (hx : Odd x) (hne : x ≠ 1) :
    1 ≤ Nat.log 3 x := by
  have := Nat.odd_iff.mp hx
  exact Nat.le_log_of_pow_le (by decide) (by omega)

theorem pay_windows (h : Trace a b d g) (wi : Windows n I) (hd : ∀ i ∈ I, ¬ Clean g i) :
    I.card ≤ rounded g n := by
  let S := I.image Nat.succ
  have disj : Disjoint I S := by
    apply disjoint_left.mpr
    intro k hk hS
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hS
    exact (wi i hi).2 hk
  have sub : I ∪ S ⊆ range n := by
    intro k hk
    apply mem_range.mpr
    rcases mem_union.mp hk with hi|hs
    · have := (wi k hi).1
      omega
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      exact (wi i hi).1
  have hs := sum_le_sum_of_subset (f := fun i => Nat.log 3 (g i)) sub
  rw [sum_union disj] at hs
  unfold S at hs
  rw [sum_image (fun _ _ _ _ he => Nat.succ.inj he),← sum_add_distrib] at hs
  apply le_trans _ hs
  rw [card_eq_sum_ones]
  apply sum_le_sum
  intro i hi
  by_cases he : g i = 1
  · have hne : g (i+1) ≠ 1 := fun hh => hd i hi ⟨he,hh⟩
    exact (charge (h.step _).odd.1 hne).trans (Nat.le_add_left _ _)
  · exact (charge (h.step _).odd.1 he).trans (Nat.le_add_right _ _)

theorem reciprocal_cost (h : Trace a b d g) (wi : Windows n I) (wj : Windows n J)
    (opp : ∀ i ∈ I, ∀ j ∈ J, 4 ∣ a (i+1) ∧ Absorbs a i j ∧ Absorbs a j i) :
    min I.card J.card ≤ rounded g n := by
  by_cases hc : ∃ i ∈ I, Clean g i
  · obtain ⟨i,hi,hc⟩ := hc
    refine (min_le_right _ _).trans (pay_windows h wj ?_)
    intro j hj
    obtain ⟨h₄,h₁,h₂⟩ := opp i hi j hj
    exact conflict h h₄ h₁ h₂ hc
  · push Not at hc
    exact (min_le_left _ _).trans (pay_windows h wi hc)

/-- Under rises at most three it suffices that each side have more
than n/4 windows by an additive margin depending on the initial state. -/
theorem terminate_of_reciprocity {x : ℚ} {s : ℕ}
    (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (wi : Windows n I) (wj : Windows n J)
    (opp : ∀ i ∈ I, ∀ j ∈ J,
      4 ∣ A x s (i+1) ∧ Absorbs (A x s) i j ∧ Absorbs (A x s) j i)
    (dense : 3*n + A x s 0 + 3*excessRise (A x s) n + 12 <
      12*min I.card J.card + A x s n) :
    greedyUnitFractionRem {i | Odd i} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨d,g,h⟩ := upstream hx ho bad hs
  have := reciprocal_cost h wi wj opp
  have := rounded_bound h n
  omega

#print axioms clean_congruence
#print axioms conflict
#print axioms pay_windows
#print axioms reciprocal_cost
#print axioms terminate_of_reciprocity

end OddSynthesis
