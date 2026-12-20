import FourPeak
import FourEscape
import Rounded

/-!
# A four-prime criterion with sparse exceptions and arbitrary heights

Count only windows starting at an odd numerator and wholly contained
in a given initial segment. The same excess-rise budget as in Rounded
pays for all jumps exceeding three.
-/

open OddAudit OddSynthesis Filter Erdos282 Finset
namespace OddGreedy.Four

variable {a b d g : ℕ → ℕ}

/-- Five consecutive numerators containing at least five distinct prime factors. -/
noncomputable def wide (a : ℕ → ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (range (n-3)).filter (fun i => Odd (a i) ∧ ¬ThinAt a i)

theorem mem_wide {i n : ℕ} :
    i ∈ wide a n ↔ i+4 ≤ n ∧ Odd (a i) ∧ ¬ThinAt a i := by
  simp only [wide,mem_filter,mem_range]
  exact and_congr_left' (by omega)

theorem wide_mono {i j : ℕ} (hij : i ≤ j) : (wide a i).card ≤ (wide a j).card := by
  apply card_le_card
  intro k hk
  have ht := mem_wide.mp hk
  exact mem_wide.mpr ⟨ht.1.trans hij,ht.2⟩

private theorem wide_inc {p k i : ℕ} (hl : p < k+4) (hu : k+4 ≤ i) (ho : Odd (a k))
    (bad : ¬ThinAt a k) : (wide a p).card < (wide a i).card := by
  apply card_lt_card
  constructor
  · intro j hj
    obtain ⟨hh,hj⟩ := mem_wide.mp hj
    exact mem_wide.mpr ⟨by omega,hj⟩
  · intro h
    have := (mem_wide.mp (h (mem_wide.mpr ⟨hu,ho,bad⟩))).1
    omega

private theorem excess_mono {i j : ℕ} (hij : i ≤ j) : excessRise a i ≤ excessRise a j :=
  sum_le_sum_of_subset (range_mono hij)

private theorem small_excess (h : Trace a b d g) {i j : ℕ}
    (he : excessRise a j < excessRise a i + 2) (k : ℕ) (h₁ : i ≤ k) (h₂ : k < j) :
    a (k+1) ≤ a k + 3 := by
  have h₃ := excess_mono (a := a) h₁
  have h₄ := excess_mono (a := a) (show k+1 ≤ j by omega)
  have hs : excessRise a (k+1) = excessRise a k + (a (k+1) - (a k + 3)) := by
    rw [excessRise,sum_range_succ]; rfl
  have := parity h k
  omega

private theorem growth {i j : ℕ} (hij : i ≤ j) :
    a j + 3*i + excessRise a i ≤ a i + 3*j + excessRise a j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have hs : excessRise a (j+1) = excessRise a j + (a (j+1) - (a j + 3)) := by
      rw [excessRise,sum_range_succ]; rfl
    omega

private theorem back (h : Trace a b d g) {i p : ℕ} (ho : Odd (a i))
    (hp : p ≤ i) (even : (i-p)%2 = 0) : Odd (a p) := by
  have hh := h.parity_shift p (i-p)
  rw [Nat.add_sub_of_le hp,Nat.add_mod] at hh
  simp only [T,Nat.mul_mod,Nat.odd_iff.mp (h.odd_cost _),one_mul,Nat.mod_mod] at hh
  exact Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho; omega)

def credit (x : ℕ) := if 15 ≤ x then 3*(x-7) else 0

private theorem credit_bounds (x : ℕ) (hx : Odd x) :
    credit x ≤ 3*(x-7) ∧ 3*x ≤ credit x + 39 := by
  have := Nat.odd_iff.mp hx
  unfold credit
  split <;> omega

private theorem charge {p i : ℕ} (hp : p ≤ i) (ho : Odd (a p)) :
    i + credit (a i) + 10*p + 3*excessRise a p ≤
      p + credit (a p) + 10*i + 3*excessRise a i + 18 := by
  have hl := credit_bounds _ ho
  have hh := growth (a := a) hp
  have hm := excess_mono (a := a) hp
  unfold credit at *
  split_ifs at * <;> omega

set_option maxHeartbeats 1500000 in
/-- Count wide odd-start windows, with a credit for high odd endpoints. -/
theorem odd_bound (h : Trace a b d g) (i : ℕ) (ho : Odd (a i)) :
    i + credit (a i) ≤ 3*a 0 + 29 + 58*(wide a i).card + 42*excessRise a i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_contra! fail
    have big : 6 ≤ i := by
      have hg := growth (a := a) (show 0 ≤ i by omega)
      unfold credit at fail
      split at fail <;> omega
    have prior (p : ℕ) (hlt : p < i) (hp : Odd (a p)) :
        i + credit (a i) > p + credit (a p) := by
      have := ih p hlt hp
      have := wide_mono (a := a) hlt.le
      have := excess_mono (a := a) hlt.le
      omega
    by_cases hi : 15 ≤ a i
    · have eq : i-6+6 = i := by omega
      have he : excessRise a i < excessRise a (i-6)+2 := by
        have hp := back h (p := i-6) ho (by omega) (by omega)
        have hi₀ := ih (i-6) (by omega) hp
        have hw := wide_mono (a := a) (show i-6 ≤ i by omega)
        have ht := charge (show i-6 ≤ i by omega) hp
        omega
      apply no_peak h (i-6)
      · rw [eq]
        exact small_excess h he
      · intro k hk
        by_contra bad
        have op := back h (p := i-4) ho (by omega) (by omega)
        have ok := back h (p := k) ho (by omega) (by omega)
        have ihp := ih (i-4) (by omega) op
        have hw := wide_inc (p := i-4) (i := i) (by omega) (by omega) ok bad
        have hm := excess_mono (a := a) (show i-4 ≤ i by omega)
        have ht := charge (show i-4 ≤ i by omega) op
        omega
      · rwa [eq]
      · rwa [eq]
      · rw [eq]
        intro j hj oj
        by_contra! larger
        have he' : i-6+j < i := by
          have : i-6+j ≠ i := fun e => by rw [e] at larger; omega
          omega
        have hp := prior _ he' oj
        have up := Nat.odd_iff.mp oj
        have ui := Nat.odd_iff.mp ho
        unfold credit at hp
        split_ifs at hp <;> omega
    · have hc : credit (a i) = 0 := if_neg hi
      have long : 24 ≤ i := by omega
      have he : excessRise a i < excessRise a (i-24)+2 := by
        have hp := back h (p := i-24) ho (by omega) (by omega)
        have hi₀ := ih (i-24) (by omega) hp
        have hw := wide_mono (a := a) (show i-24 ≤ i by omega)
        omega
      obtain ⟨p,hl,hu,op,hp⟩ := escape_local h (i-24)
        (fun j hj hj' => small_excess h he j hj (by omega))
      have ht := prior p (by omega) op
      have he' : credit (a p) = 3*(a p-7) := if_pos hp
      omega

/-- No assumptions about rises, choices, or cancellations. -/
theorem bound (h : Trace a b d g) (n : ℕ) :
    n ≤ 3*a 0 + 30 + 58*(wide a n).card + 42*excessRise a n := by
  cases n with
  | zero => omega
  | succ n =>
    have hp := parity h n
    by_cases ho : Odd (a (n+1))
    · have := odd_bound h _ ho
      omega
    rw [Nat.odd_iff] at ho
    have hb := odd_bound h n (Nat.odd_iff.mpr (by omega))
    have hw := wide_mono (a := a) (show n ≤ n+1 by omega)
    have hr := excess_mono (a := a) (show n ≤ n+1 by omega)
    omega

variable {x : ℚ} {s : ℕ}

/-- A single failure at any horizon gives termination of the actual recursion. -/
theorem terminate_of_few (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (n : ℕ) (few : 3*A x s 0 + 30 + 58*(wide (A x s) n).card + 42*excessRise (A x s) n < n) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨d,g,h⟩ := upstream hx ho bad hs
  exact few.not_ge (bound h n)

/-- Five consecutive numerators, starting at an odd one, suffice.
Their prime support may vary from window to window. -/
theorem terminate_of_four (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (up : ∀ i, A x s (i+1) ≤ A x s i + 3) (thin : Thin (A x s)) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  let n := 3*A x s 0 + 31
  apply terminate_of_few hx ho hs n
  have hw : wide (A x s) n = ∅ := by
    apply eq_empty_of_forall_notMem
    intro k hk
    have ht := mem_wide.mp hk
    exact ht.2.2 (thin k ht.2.1)
  have hr : excessRise (A x s) n = 0 :=
    sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (up i)
  rw [hw,card_empty,hr]
  unfold n
  omega

#print axioms odd_bound
#print axioms bound
#print axioms terminate_of_few
#print axioms terminate_of_four
end OddGreedy.Four
