import Branches

/-! The three remaining prefixes and their possible input residues. -/
namespace OddGreedy.Descent

def origin : List ℕ → ℕ → ℕ
  | [], a => a
  | j::w, _ => origin w j

theorem Walk.prepend {b y w c z} (s : Walk y w c z) (hb : Odd b)
    (e : Edge 2 b (origin w c) y) : Walk b (w ++ [2]) c z := by
  induction s with
  | start a hy => exact (Walk.start 2 hb).push e
  | push _ f ih => exact (ih e).push f

theorem fork_three {b : ℕ} (hb : Odd b) (h : Survives 3 b 21) : Fork b :=
  case_3 (Walk.start 3 hb) h

theorem fork_two {b : ℕ} (hb : Odd b) (h : Survives 2 b 22) :
    ∃ y, Edge 2 b 3 y ∧ Fork y := by
  obtain ⟨c,y,e,t⟩ := h
  have ho := Nat.odd_iff.mp hb
  have hcon := e.congr
  unfold Nat.ModEq at hcon
  have hp := e.pos
  have hu := e.bound
  obtain rfl | rfl : c = 1 ∨ c = 3 := by omega
  · obtain ⟨j,z,hj,_⟩ := t
    have h' := hj.congr
    unfold Nat.ModEq at h'
    have hyo := Nat.odd_iff.mp ((Walk.start 2 hb).push e).odd
    have := hj.pos
    have := hj.bound
    omega
  · exact ⟨y,e,fork_three ((Walk.start 2 hb).push e).odd t⟩

abbrev Box := List (ℕ × List ℕ)

def Inside (b : ℕ) : Box → Prop
  | [] => True
  | (m,R)::xs => b % m ∈ R ∧ Inside b xs

instance instInside (b : ℕ) : (s : Box) → Decidable (Inside b s)
  | [] => isTrue trivial
  | (_,_)::s => @instDecidableAnd _ _ (inferInstanceAs (Decidable (_ ∈ (_ : List ℕ))))
      (instInside b s)

end OddGreedy.Descent
