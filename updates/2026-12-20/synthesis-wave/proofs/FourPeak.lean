import FourCore
import FourAlt
import FourLow

/-!
# Every large odd peak fails the four-prime test

It suffices to look six steps back. For high peaks, two reflections
force the forbidden repeated rise. For small peaks, use the certificate.
-/

open OddAudit
namespace OddGreedy.Four

variable {a b d g : ℕ → ℕ}

theorem unit_cost (h : Trace a b d g) (j : ℕ)
    (hb : 2*a j ≤ 3*a (j+1)) : g j = 1 := by
  have hg := Nat.odd_iff.mp (h.step j).odd.1
  have hgap := (h.step j).gap
  by_contra hne
  have := Nat.mul_le_mul_right (a (j+1)) (show 3 ≤ g j by omega)
  omega

set_option maxHeartbeats 1600000 in
theorem high (h : Trace a b d g) (i : ℕ)
    (up : ∀ j, i ≤ j → j < i+6 → a (j+1) ≤ a j +3)
    (thin : ∀ j, (j = i ∨ j = i+2) → ThinAt a j) (ho : Odd (a (i+6))) (hl : 130 < a (i+6))
    (top : ∀ j ≤ 6, Odd (a (i+j)) → a (i+j) ≤ a (i+6)) : False := by
  have p0 := parity h i
  have p1 := parity h (i+1)
  have p2 := parity h (i+2)
  have p3 := parity h (i+3)
  have p4 := parity h (i+4)
  have p5 := parity h (i+5)
  have u0 := up i (by omega) (by omega)
  have u1 := up (i+1) (by omega) (by omega)
  have u2 := up (i+2) (by omega) (by omega)
  have u3 := up (i+3) (by omega) (by omega)
  have u4 := up (i+4) (by omega) (by omega)
  have u5 := up (i+5) (by omega) (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at p1 p2 p3 p4 p5 u1 u2 u3 u4 u5
  have h₆ := Nat.odd_iff.mp ho
  have o₀ : Odd (a i) := Nat.odd_iff.mpr (by omega)
  have o₂ : Odd (a (i+2)) := Nat.odd_iff.mpr (by omega)
  have o₄ : Odd (a (i+4)) := Nat.odd_iff.mpr (by omega)
  have t₀ : a i ≤ a (i+6) := top 0 (by decide) o₀
  have t₂ := top 2 (by decide) o₂
  have t₄ := top 4 (by decide) o₄
  have one : ∀ j < 6, g (i+j) = 1 := by
    intro j hj
    apply unit_cost h
    interval_cases j <;> norm_num [Nat.add_assoc] <;> omega
  have s := R3.pair_of_steps (h.step (i+4)) (h.step (i+5))
  simp only [Nat.add_assoc,Nat.reduceAdd] at s
  have he := s.even_middle (h.two _) (h.two _) (h.two _) (Nat.even_iff.mpr (by omega))
    (by omega) (by omega)
  have cop : (a (i+4)).Coprime (a (i+6)) := by
    apply apart o₄ (.inl (by omega)) (by omega)
    intro h6 h3
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3)
      h3 (by omega : 3 ∣ a (i+5)) s.left
  have e₂ : a (i+2) = a (i+6) :=
    reflect h (i+2) _ (fun j h1 h2 => up j (by omega) (by omega)) (thin _ (.inr rfl)) hl t₂ t₄ le_rfl (.inr rfl) (show a (i+6) ≤ a (i+4)+6 by omega) (Nat.le_add_right _ _) o₄ cop
  have e₀ : a i = a (i+4) :=
    reflect h i _ (fun j h1 h2 => up j (by omega) (by omega)) (thin _ (.inl rfl)) hl t₀ t₂ t₄ (.inl e₂) (by omega) (by omega) o₂ (by rwa [e₂,Nat.coprime_comm])
  exact alt_short h i up o₀ one e₀.symm e₂.symm (by omega)

theorem no_peak (h : Trace a b d g) (i : ℕ)
    (up : ∀ j, i ≤ j → j < i+6 → a (j+1) ≤ a j +3)
    (thin : ∀ j, (j = i ∨ j = i+2) → ThinAt a j) (ho : Odd (a (i+6))) (hl : 15 ≤ a (i+6))
    (top : ∀ j ≤ 6, Odd (a (i+j)) → a (i+j) ≤ a (i+6)) : False := by
  rcases le_or_gt (a (i+6)) 130 with hb|hb
  · exact low h i up thin ho hl hb top
  · exact high h i up thin ho hb top

#print axioms high
#print axioms no_peak
end OddGreedy.Four
