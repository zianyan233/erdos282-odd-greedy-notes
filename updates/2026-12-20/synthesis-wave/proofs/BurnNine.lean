import BurnSigns

/-!
# A fall of at least nine in at most three uncancelled steps

At a turn the odd numerator changes from 1 to 2 modulo 3. Use two
additional steps on each side, with 3 in the denominator throughout.
-/

open OddAudit
namespace OddGreedy.Burn

private theorem after {y z c d : ℕ} (big : z+3 ≤ y) (hz : z%3=2) (odd : z%2=1)
    (ec : c%2=0) (nc : ¬ 3 ∣ c) (nd : ¬ 3 ∣ d)
    (lo : c ≤ z+3) (ne : c ≠ z+3) (up : d ≤ c+3) (hc : Center z c d) :
    c+9 ≤ y ∨ d+9 ≤ y := by
  have mod4 := (hc.mod_four ec).1
  by_contra! small
  have opt : c+5=z ∨ c+3=z ∨ c+1=z ∨ c=z+1 := by
    clear * - big small lo ne odd ec
    omega
  have opt' : c+3=z ∨ c+1=z := by
    clear * - opt hz nc
    rcases opt with he|he|he|he <;> omega
  have alt : d+2=z ∨ d=z+2 := by
    clear * - small big odd opt' mod4 up
    omega
  have e : c+1=z ∧ d=c+3 := by
    rcases alt with ee|ee
    · clear * - ee hz nd; omega
    clear * - opt' up ee
    omega
  have := hc.neg_three ec nc (Or.inr ⟨e.1.symm,e.2⟩)
  omega

private theorem before {a b x y z : ℕ} (ex : x=y+5) (ez : z=y+3) (pos : 0 < y)
    (odd : Odd x) (eb : b%2=0) (one : x%3=1) (two : y%3=2)
    (na : ¬ 3 ∣ a) (nb : ¬ 3 ∣ b) (ab : b ≤ a+3) (bx : x ≤ b+3)
    (h₁ : Center a b x) (h₂ : Center b x y) (h₃ : Center x y z) :
    a ≥ y+9 ∨ b ≥ y+9 := by
  by_contra! small
  have mode := (h₁.mod_four eb).1
  have oh := Nat.odd_iff.mp odd
  have alt : b+3=x ∨ b=x+1 := by omega
  apply incompatible one two ex _ (h₃.fifteen pos (Or.inr ⟨ex,ez⟩))
  rcases alt with e|e
  · exact h₂.fifteen (by omega) (Or.inl ⟨e,ex.symm⟩)
  exact h₂.five odd one e ex.symm

set_option maxHeartbeats 1200000 in
theorem seven {a b x y z c d : ℕ} (odd : Odd x) (one : x%3=1) (two : z%3=2)
    (eb : b%2=0) (ey : y%2=0) (ec : c%2=0) (oz : z%2=1)
    (na : ¬ 3 ∣ a) (nb : ¬ 3 ∣ b) (ny : ¬ 3 ∣ y) (nc : ¬ 3 ∣ c) (nd : ¬ 3 ∣ d)
    (u₁ : b ≤ a+3) (u₂ : x ≤ b+3) (u₃ : y ≤ x+3) (u₄ : z ≤ y+3)
    (u₅ : c ≤ z+3) (u₆ : d ≤ c+3)
    (h₁ : Center a b x) (h₂ : Center b x y) (h₃ : Center x y z)
    (h₄ : Center y z c) (h₅ : Center z c d)
    (avoid : y=z+3 → c=y → z%4=1) :
    a ≥ y+9 ∨ b ≥ y+9 ∨ x ≥ z+9 ∨ y ≥ c+9 ∨ y ≥ d+9 := by
  by_cases big : x ≥ z+9
  · exact Or.inr (Or.inr (Or.inl big))
  have oh := Nat.odd_iff.mp odd
  have mod4 := (h₃.mod_four ey).1
  have low : x=z+2 := by clear * - big one two oh oz u₃ u₄ mod4; omega
  have cases : (x=y+5 ∧ z=y+3) ∨ (x=y+3 ∧ z=y+1) ∨
      (x+1=y ∧ z+3=y) ∨ (x+3=y ∧ z+5=y) := by
    clear * - low one oh ey ny u₃ u₄
    omega
  rcases cases with e|e|e|e
  · have hv := before e.1 e.2 (by omega) odd eb one (by omega) na nb u₁ u₂ h₁ h₂ h₃
    exact hv.elim Or.inl (fun v => Or.inr (Or.inl v))
  · have := h₃.neg_three ey ny (Or.inl e)
    omega
  · have no : c ≠ z+3 := by
      intro ee
      have hz := avoid (by omega) (by omega)
      have hh := (h₃.mod_four ey).2 (by omega)
      omega
    exact Or.inr (Or.inr (Or.inr (after (by omega) two oz ec nc nd u₅ no u₆ h₅)))
  · have no : c ≠ z+3 := by
      intro ee
      exact incompatible (by omega : y%3=1) two e.2.symm
        (h₃.fifteen (by omega) (Or.inl e)) (h₄.fifteen (by omega) (Or.inr ⟨e.2.symm,ee⟩))
    exact Or.inr (Or.inr (Or.inr (after (by omega) two oz ec nc nd u₅ no u₆ h₅)))

variable {a b d g : ℕ → ℕ} {i : ℕ}

/-- The start of the turn is i+2. The output can be any of the
five indicated one-sided or central short intervals. -/
theorem nine (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (turn' : Turn a b g (i+2)) (three : ∀ j ≤ 6, 3 ∣ b (i+j))
    (one : ∀ j < 6, g (i+j) = 1) (high : 6 ≤ a (i+4)) :
    ∃ j k, i ≤ j ∧ j < k ∧ k ≤ i+6 ∧ k ≤ j+3 ∧ a k+9 ≤ a j := by
  obtain ⟨odd,ox,oz,_⟩ := turn'
  change a (i+4) % 3 = 2 at oz
  have p₁ := Four.parity h (i+1)
  have p₂ := Four.parity h (i+2)
  have p₃ := Four.parity h (i+3)
  have p₄ := Four.parity h (i+4)
  simp only [Nat.add_assoc,Nat.reduceAdd] at p₁ p₂ p₃ p₄
  have oh := Nat.odd_iff.mp odd
  have clean (j) (hj : j ≤ 4) :
      Center (a (i+j)) (a (i+j+1)) (a (i+j+2)) :=
    center h (one j (by omega)) (one (j+1) (by omega))
  have avoid (j) (hj : j ≤ 6) : ¬ 3 ∣ a (i+j) := fun e =>
    Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) e (three _ hj) (h.step _).ab
  have rev (e : a (i+3)=a (i+4)+3) (f : a (i+5)=a (i+3)) : a (i+4)%4=1 := by
    have pair := R3.pair_of_steps (h.step (i+3)) (h.step (i+4))
    simp only [Nat.add_assoc,Nat.reduceAdd,f] at pair
    exact pair.equal_even (h.two _) (h.two _) (Nat.odd_iff.mpr (by omega)) (by omega) (by omega)
  have alt := seven (a := a i) (b := a (i+1)) (y := a (i+3)) (c := a (i+5)) (d := a (i+6))
    odd ox oz (by omega) (by omega) (by omega) (by omega)
    (avoid 0 (by decide)) (avoid 1 (by decide)) (avoid 3 (by decide))
    (avoid 5 (by decide)) (avoid 6 (by decide))
    (rise i) (rise (i+1)) (rise (i+2)) (rise (i+3)) (rise (i+4)) (rise (i+5))
    (clean 0 (by decide)) (clean 1 (by decide)) (clean 2 (by decide))
    (clean 3 (by decide)) (clean 4 (by decide)) rev
  rcases alt with e|e|e|e|e
  · exact ⟨i,i+3,by omega,by omega,by omega,by omega,e⟩
  · exact ⟨i+1,i+3,by omega,by omega,by omega,by omega,e⟩
  · exact ⟨i+2,i+4,by omega,by omega,by omega,by omega,e⟩
  · exact ⟨i+3,i+5,by omega,by omega,by omega,by omega,e⟩
  exact ⟨i+3,i+6,by omega,by omega,by omega,by omega,e⟩

end OddGreedy.Burn
