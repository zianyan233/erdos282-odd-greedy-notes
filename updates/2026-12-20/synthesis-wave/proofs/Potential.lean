import FormalConjectures.ErdosProblems.«282»

/-!
A two-step estimate for the rounded cost of cancellation in the odd greedy
algorithm. The potential depends on the ordered pair of neighboring numerators.
Only inputs below 37 need the pair congruence.
-/

namespace OddSynthesis

/-- The correction to the linear potential, in units of one numerator. -/
def rebate (x y : ℕ) : ℕ :=
  if x = 2 then 12 else if x = 3 then 10 else
  if x = 4 then (if y = 7 then 2 else 8) else
  if x = 5 then (if y = 8 then 0 else 6) else
  if x = 6 then 4 else if x = 7 then 2 else
  if x = 8 then (if y = 3 ∨ y = 9 then 6 else 0) else
  if x = 9 then 4 else if x % 3 = 1 then 2 else 0

theorem rebate_le (x y : ℕ) : rebate x y ≤ 12 := by
  unfold rebate
  split_ifs <;> decide

def penalty (x y : ℕ) : ℕ := 3 * (y - (x + 3))

def Legal (x y g : ℕ) : Prop :=
  2 ≤ y ∧ (x+y)%2 = 1 ∧ g%2 = 1 ∧ g*y < 2*x ∧ x.Coprime (g*y)

instance (x y g) : Decidable (Legal x y g) := by unfold Legal; infer_instance

private def scan (k : ℕ) (f : ℕ → Bool) : Bool := (List.range k).all f

private theorem at_index {k i : ℕ} {f : ℕ → Bool} (h : scan k f = true) (hi : i < k) :
    f i = true :=
  List.all_eq_true.mp h _ (List.mem_range.mpr hi)

private def checkPair (x y g : ℕ) : Bool :=
  if Legal x y g ∧ x + 3 + penalty x y < 12 * Nat.log 3 g + y + rebate x y then
    scan (2*y) fun z => scan ((2*y-1)/z+1) fun h =>
      if Legal y z h ∧ x + 3 + penalty x y + rebate y z <
          12 * Nat.log 3 g + y + rebate x y then
        scan (2*y*g) fun r => decide (r%2 ≠ 1 ∨ (x*r^2 + g*h*z)%(2*y*g) ≠ 0)
      else true
  else true

private def checkAll : Bool :=
  scan 37 fun x => scan (2*x) fun y => scan ((2*x-1)/y+1) (checkPair x y)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem checked : checkAll = true := by decide +kernel

private lemma Legal.bounds {x y g : ℕ} (s : Legal x y g) :
    y < 2*x ∧ g < (2*x-1)/y+1 := by
  obtain ⟨hy,_,ho,hu,_⟩ := s
  exact ⟨(Nat.le_mul_of_pos_left y (show 0 < g by omega)).trans_lt hu,
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < y)).mpr (by omega))⟩

private lemma small_case {x y z g h d : ℕ} (hx : x < 37)
    (s : Legal x y g) (t : Legal y z h) (hd : Odd d)
    (he : 2*y*g ∣ x*d^2 + g*h*z) :
    12 * Nat.log 3 g + y + rebate x y ≤ x + 3 + penalty x y + rebate y z := by
  by_contra! hn
  have bad : x + 3 + penalty x y < 12 * Nat.log 3 g + y + rebate x y := by omega
  have hc := at_index (at_index (at_index (show
    scan 37 (fun a => scan (2*a) fun b => scan ((2*a-1)/b+1) (checkPair a b)) = true
      from checked) hx) s.bounds.1) s.bounds.2
  rw [checkPair, if_pos ⟨s,bad⟩] at hc
  have hs := at_index (at_index hc t.bounds.1) t.bounds.2
  rw [if_pos ⟨t,hn⟩] at hs
  have hp : 0 < 2*y*g := by
    have := s.1
    have hg : 0 < g := by have := s.2.2.1; omega
    positivity
  have hm := of_decide_eq_true (at_index hs (Nat.mod_lt d hp))
  have h2 : 2 ∣ 2*y*g := dvd_mul_of_dvd_left (dvd_mul_right 2 y) _
  rw [Nat.mod_mod_of_dvd _ h2, Nat.odd_iff.mp hd] at hm
  apply hm.resolve_left (by simp)
  rw [Nat.add_mod, Nat.mul_mod x, Nat.pow_mod (d % _), Nat.mod_mod]
  have hh := Nat.mod_eq_zero_of_dvd he
  rw [Nat.add_mod, Nat.mul_mod x, Nat.pow_mod d] at hh
  exact hh

private lemma high_rebate {x : ℕ} (hx : 10 ≤ x) (y : ℕ) :
    rebate x y = if x%3 = 1 then 2 else 0 := by
  unfold rebate
  split_ifs <;> omega

private lemma exponential (k : ℕ) (hk : 4 ≤ k) : 12*k ≤ 3^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private lemma large_case {x y g : ℕ} (hx : 37 ≤ x) (s : Legal x y g) (z : ℕ) :
    12 * Nat.log 3 g + y + rebate x y ≤ x + 3 + penalty x y + rebate y z := by
  have hy := s.1
  have ho := s.2.1
  have hg : g ≠ 0 := by have := s.2.2.1; omega
  have hl := (Nat.mul_le_mul_right y (Nat.pow_log_le_self 3 hg)).trans_lt s.2.2.2.1
  rw [high_rebate (by omega : 10 ≤ x)]
  unfold penalty
  generalize Nat.log 3 g = k at hl ⊢
  have hr : (if x%3 = 1 then 2 else 0) ≤ 2 := by split <;> decide
  by_cases hk : 4 ≤ k
  · have hm := (Nat.mul_le_mul_right y (exponential k hk)).trans_lt hl
    have hn : 24*k + 2*y ≤ 12*k*y + 4 := by nlinarith only [hk,hy]
    omega
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · by_cases h : y = x+3
    · rw [high_rebate (by omega : 10 ≤ y)]
      split_ifs <;> omega
    · omega
  all_goals
    norm_num at hl ⊢
    omega

/-- Every transition is checked together with the following transition. -/
theorem cost_step {x y z g h d : ℕ} (s : Legal x y g) (t : Legal y z h)
    (hd : Odd d) (he : 2*y*g ∣ x*d^2 + g*h*z) :
    12 * Nat.log 3 g + y + rebate x y ≤ x + 3 + penalty x y + rebate y z := by
  rcases lt_or_ge x 37 with hx|hx
  · exact small_case hx s t hd he
  · exact large_case hx s z

#print axioms checked
#print axioms small_case
#print axioms large_case
#print axioms cost_step

end OddSynthesis
