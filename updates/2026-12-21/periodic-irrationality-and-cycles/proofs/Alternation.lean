import BaseCycles

/-!
# Branch counting with only the parity condition

The limiting word of a sequence of longer and longer windows need not
come with an infinite integer orbit. Here we adapt pair, many and
Frame.incompatible from the reference CriticalValues and Global modules
to their actual arithmetic requirement, alternating parity.
-/

namespace OddGreedy.PowerTest.Windows
open Polynomial Polynomial.Bivariate Curves Mahler Moving Filter
noncomputable section
set_option maxHeartbeats 1200000

variable {a : ℕ → ℕ} {f g : ℕ → ℝ*}

def Alternating (a : ℕ → ℕ) := ∀ i, (a i+a (i+1))%2 = 1

lemma parity_pair (hb : Alternating a) (i : ℕ) :
    ∃ j, 2*i ≤ j ∧ j < 2*i+2 ∧ selected a j := by
  have hh : (∀ᶠ n in U, 2 ∣ a (n+2*i)) ∨ (∀ᶠ n in U, 2 ∣ a (n+(2*i+1))) := by
    apply Ultrafilter.eventually_or.mp
    exact Eventually.of_forall fun n => by rw [← Nat.add_assoc]; have := hb (n+2*i); omega
  have ho (j : ℕ) (h : ∀ᶠ n in U, 2 ∣ a (n+j)) : selected a j := by
    filter_upwards [h] with n hn
    exact ⟨hn,Nat.odd_iff.mpr (by have := hb (n+j); omega)⟩
  rcases hh with h|h
  · exact ⟨_,le_rfl,by omega,ho _ h⟩
  exact ⟨_,by omega,by omega,ho _ h⟩

lemma parity_many (ha : Word a) (hb : Alternating a) (m : ℕ) :
    ∃ S : Finset (AlgebraicClosure F), S.card = m ∧ ∀ y ∈ S, ∃ x,
      aeval x (block (letter a ha) (2*m)) = y ∧
      aeval x (derivative (block (letter a ha) (2*m))) = 0 := by
  classical
  choose j hj hk hs using parity_pair hb
  let f := algebraMap F (AlgebraicClosure F)
  let v := fun i : Fin m => f (pushed (letter a ha) (j i.val) (2*m))
  have hn (i l : Fin m) (h : i < l) : v i ≠ v l := by
    intro he
    have h₁ := hk i
    have h₂ := hj l
    have h₃ := hk l
    exact disjoint ha (by omega : j i < j l) (by omega : j l < 2*m)
      (hs i) (hs l) (f.injective he)
  have hi : Function.Injective v := by
    intro i l he
    rcases lt_trichotomy i l with h|h|h
    · exact (hn i l h he).elim
    · exact h
    · exact (hn l i h he.symm).elim
  refine ⟨Finset.univ.image v,by rw [Finset.card_image_of_injective _ hi,Finset.card_univ,
    Fintype.card_fin],?_⟩
  intro y hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  exact hit (letter a ha) (letter_ne ha) (j i) (2*m) (by have := hk i; omega)

lemma parity_incompatible (h : Frame a f g) (hb : Alternating a) {N : ℕ}
    (hN : ∀ s, ∃ c : Box N → F, (∃ j, c j ≠ 0) ∧
      ∑ j, algebraMap F ℝ* (c j) * (g s ^ j.1.val * f s ^ j.2.val) = 0) : False := by
  have curves (s : ℕ) : ∃ A : (↥F)[X][Y], Irreducible A ∧
      aevalAeval (f s) (g s) A = 0 ∧ (swap A).natDegree ≤ N ∧ A.natDegree ≤ N := by
    obtain ⟨c,hc,hv⟩ := hN s
    exact Curves.extract hc hv
  obtain ⟨A,hA,hA₀,_⟩ := curves 0
  let m := (exceptional A).natDegree + (N+N)*N + 1
  obtain ⟨D,hD,hD₀,h₁,h₂⟩ := curves (2*m)
  obtain ⟨S,hs,hh⟩ := parity_many h.word hb m
  obtain ⟨c,hc,he⟩ := h.wave_eval (2*m)
  have ht (i) := faster (h.big i)
  have hu := Curves.count _ _ (ht 0) (h.Z_far 0) hA hA₀ hD h₁ h₂
    (block (letter a h.word) (2*m)) (2^(2*m)) (by positivity) c hc
    (by rw [h.block_eval]; exact ht _) (by rw [h.block_eval,he]; exact hD₀) S hh
  rw [hs] at hu
  exact Nat.not_succ_le_self _ hu

end
end OddGreedy.PowerTest.Windows
