import Density

/-! Factor the previous exceptional sets and prove inclusion of the new ones. -/
namespace OddGreedy.Descent
open DirectSlices

def prior2 : Box := [(4,[3]), (9,[7,8]), (5,[1,3,4]), (7,[1,2,3,5,6])]
def prior3 : Box := [(2,[1]), (9,[8]), (5,[2,4]), (7,[1,2,4,5,6])]

def projects : Box → Box → Bool
  | _, [] => true
  | [], _::_ => false
  | (m,s)::t, (n,r)::u =>
    m % n == 0 && s.all (fun x => r.contains (x%n)) && projects t u

theorem project {b : ℕ} {s t : Box} (h : Inside b s) (hp : projects s t) : Inside b t := by
  induction s generalizing t with
  | nil => cases t with
    | nil => trivial
    | cons => simp [projects] at hp
  | cons v s ih =>
    obtain ⟨m,r⟩ := v
    cases t with
    | nil => trivial
    | cons w t =>
      obtain ⟨n,q⟩ := w
      simp only [projects, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
      rw [Inside] at h ⊢
      have hx := hp.1.2 _ h.1
      rw [Nat.mod_mod_of_dvd b (Nat.dvd_of_mod_eq_zero hp.1.1)] at hx
      exact ⟨by simpa using hx, ih h.2 hp.2⟩

theorem periodic_reduce {P : ℕ → Prop} {m : ℕ} (h : ∀ b, P (b+m) ↔ P b) (b : ℕ) :
    P b ↔ P (b%m) := by
  have he (k : ℕ) : P (b%m+m*k) ↔ P (b%m) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← add_assoc, h, ih]
  simpa only [Nat.mod_add_div] using he (b/m)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem old_two (b : ℕ) : (Odd b ∧ ¬ TwoDivOddCovered b) ↔ Inside b prior2 := by
  have h : ∀ i : Fin 1260, ((i.val % 2 = 1) ∧ ¬ TwoDivOddCovered i.val) ↔
      Inside i.val prior2 := by decide +kernel
  rw [Nat.odd_iff, periodic_reduce twoDivOddCovered_periodic b,
    ← inside_congr prior2 (Nat.mod_modEq b 1260), ← Nat.mod_mod_of_dvd b (by decide : 2 ∣ 1260)]
  exact h ⟨b%1260,Nat.mod_lt _ (by decide)⟩

theorem old_three (b : ℕ) : (Odd b ∧ ¬ ThreeDivOddCovered b) ↔ Inside b prior3 := by
  have h : ∀ i : Fin 630, ((i.val % 2 = 1) ∧ ¬ ThreeDivOddCovered i.val) ↔
      Inside i.val prior3 := by decide +kernel
  rw [Nat.odd_iff, periodic_reduce threeDivOddCovered_periodic b,
    ← inside_congr prior3 (Nat.mod_modEq b 630), ← Nat.mod_mod_of_dvd b (by decide : 2 ∣ 630)]
  exact h ⟨b%630,Nat.mod_lt _ (by decide)⟩

theorem refines_two {b : ℕ} (h : Exceptional2 b) : Odd b ∧ ¬ TwoDivOddCovered b := by
  rw [old_two]
  rcases h with h|h|h <;> exact project h (by decide +kernel)

theorem refines_three {b : ℕ} (h : Exceptional3 b) : Odd b ∧ ¬ ThreeDivOddCovered b := by
  rw [old_three]
  rcases h with h|h|h <;> exact project h (by decide +kernel)

end OddGreedy.Descent
