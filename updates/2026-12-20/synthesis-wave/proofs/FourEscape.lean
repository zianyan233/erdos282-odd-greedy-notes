import AuditR2

/-!
# Escaping the low range on a finite block

Four consecutive uses of the forced-word certificate give five successive
edges of the eight-cycle. Every such stretch contains a rise by five.
-/

open OddAudit OddGreedy.Forced
namespace OddGreedy.Four

variable {a b d g : ℕ → ℕ}

/-- The finite certificate implication, as in PincerWindow. -/
private lemma finite_hit (h : Trace a b d g) {W : Box} {k t : ℕ}
    (hs : Supports W (b (t+1))) (hk : checked k (a t) (a (t+1)) W = true)
    (hu : ∀ j, t < j → j ≤ t+k+1 → a j < 17) :
    ∃ j, j + 6 = k ∧ nextNum (a (t+j)) (a (t+j+1)) = a (t+j+2) := by
  induction k generalizing t W with
  | zero => simp [checked] at hk
  | succ k ih =>
    have ht := h.step (t+1)
    rcases ht.continueRun hs (hu _ (by omega) (by omega))
      (h.two _) (hu _ (by omega) (by omega)) hk with ⟨rfl,h₁,_⟩|he
    · exact ⟨0,rfl,h₁⟩
    obtain ⟨j,hj,h₁⟩ := ih (ht.transport hs) he (fun z h1 h2 => hu z (by omega) (by omega))
    exact ⟨j+1,by omega,by rw [show t+(j+1) = t+1+j by omega]; exact h₁⟩

private lemma jump : ∀ j < 8, ∃ r ≤ 4, word (j+r) + 3 < word (j+r+1) := by
  decide

theorem escape_local (h : Trace a b d g) (i : ℕ)
    (up : ∀ j, i ≤ j → j < i+23 → a (j+1) ≤ a j + 3) :
    ∃ j, i ≤ j ∧ j ≤ i+23 ∧ Odd (a j) ∧ 15 ≤ a j := by
  by_contra! low
  have small (t : ℕ) (hl : i ≤ t) (hu : t ≤ i+3) :
      ∀ j, t < j → j ≤ t+19+1 → a j < 17 := by
    rintro (_|j) h₁ h₂
    · omega
    have hp := h.parity j
    simp only [T,Nat.mul_mod,Nat.odd_iff.mp (h.odd_cost _),one_mul,Nat.mod_mod] at hp
    by_cases he : Odd (a (j+1))
    · have := low (j+1) (by omega) (by omega) he
      omega
    rw [Nat.odd_iff] at he
    have ho : Odd (a j) := Nat.odd_iff.mpr (by omega)
    have := low j (by omega) (by omega) ho
    have := Nat.odd_iff.mp ho
    have := up j (by omega) (by omega)
    omega
  have rule (r : ℕ) (hr : r < 4) :
      nextNum (a (i+13+r)) (a (i+13+r+1)) = a (i+13+r+2) := by
    have hs := small (i+r) (by omega) (by omega)
    have hc : checked 19 (a (i+r)) (a (i+r+1)) start = true :=
      Certificate.valid (hs _ (by omega) (by omega))
    obtain ⟨j,hj,he⟩ := finite_hit h (initial _) hc hs
    rw [show i+r+j = i+13+r by omega] at he
    exact he
  have hp : 0 < nextNum (a (i+13+0)) (a (i+13+0+1)) := by
    rw [rule 0 (by decide)]
    exact lt_of_lt_of_le (by decide) (h.two _)
  obtain ⟨j,hj,h₁,h₂⟩ := pair_exists _ _ hp
  have pair : ∀ r ≤ 4, a (i+13+r) = word (j+r) ∧ a (i+13+r+1) = word (j+r+1) := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨h₁,h₂⟩
    | succ r ih =>
      intro hr
      obtain ⟨x,y⟩ := ih (by omega)
      have he := rule r (by omega)
      rw [x,y,word_rule] at he
      exact ⟨y,he.symm⟩
  obtain ⟨r,hr,hh⟩ := jump j hj
  obtain ⟨x,y⟩ := pair r hr
  rw [← x,← y] at hh
  exact hh.not_ge (up _ (by omega) (by omega))

theorem escape (h : Trace a b d g) (up : ∀ i, a (i+1) ≤ a i + 3) (i : ℕ) :
    ∃ j, i ≤ j ∧ j ≤ i+28 ∧ Odd (a j) ∧ 15 ≤ a j := by
  obtain ⟨j,hl,hu,ho,hj⟩ := escape_local h i (fun j _ _ => up j)
  exact ⟨j,hl,by omega,ho,hj⟩

#print axioms escape_local
#print axioms escape
end OddGreedy.Four
