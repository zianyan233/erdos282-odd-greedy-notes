import UpstreamDirectSlices

/-! Unreduced positive prefixes of the recursion with deletion. -/
namespace OddGreedy.Descent
open Erdos282 DirectSlices Filter

structure Frame (A : Set ℕ) (L a b : ℕ) : Prop where
  above : OddAbove L A
  pos : 0 < a
  small : 2 * a < b
  odd : Odd b
  fresh : a * L < b

structure Edge (a b c y : ℕ) : Prop where
  pos : 0 < c
  bound : c < 2 * a
  choice : ∃ d : ℕ, Odd d ∧ b + c = a * d ∧ y = b * d

variable {A : Set ℕ} {L a b c y : ℕ}

theorem Edge.congr (e : Edge a b c y) : b + c ≡ a [MOD 2 * a] := by
  obtain ⟨d, ⟨k, hk⟩, he, _⟩ := e.choice
  rw [he, hk, show a * (2 * k + 1) = (2 * a) * k + a by ring]
  exact Nat.ModEq.modulus_mul_add

theorem Edge.eqn (e : Edge a b c y) : a * y = b * (b + c) := by
  obtain ⟨d, _, he, hy⟩ := e.choice
  rw [he, hy]
  ring

theorem Frame.start (ha : 0 < a) (hb : Odd b) (hs : 2 * a < b) :
    Frame {n | Odd n} 0 a b :=
  ⟨oddAbove_zero, ha, hs, hb, by simp; omega⟩

theorem Frame.advance (f : Frame A L a b) {d : ℕ} (hd : Odd d)
    (h : b + c = a * d) (hc : 0 < c) (hlt : c < 2 * a) :
    Frame (A \ {d}) d c (b * d) ∧
    greedyUnitFractionRem A ((a : ℚ) / b) 0 = (c : ℚ) / (b * d : ℕ) ∧
    greedyUnitFractionRem A ((a : ℚ) / b) 0 ≠ 0 ∧
    ∀ t, greedyUnitFractionRem A ((a : ℚ) / b) (t + 1) =
      greedyUnitFractionRem (A \ {d}) ((c : ℚ) / (b * d : ℕ)) t := by
  have hs := f.small
  have hf := f.fresh
  have hL : L < d := lt_of_mul_lt_mul_left (by omega : a * L < a * d) (Nat.zero_le _)
  have he : (a * d - b) * (b * d) = c * (b * d) := by rw [show a * d - b = c by omega]
  obtain ⟨hA, rest⟩ := greedy_step_above f.above f.pos (by omega) hd hL (by omega)
    (by omega) hc (Nat.mul_pos (by omega) (by omega)) he
  exact ⟨⟨hA, hc, two_mul_lt_next_den (by omega : a < b) hd (by omega) (by omega) hc he,
    f.odd.mul hd, Nat.mul_lt_mul_of_pos_right (by omega) (by omega)⟩, rest⟩

def Survives (a b : ℕ) : ℕ → Prop
  | 0 => True
  | n+1 => ∃ c y, Edge a b c y ∧ Survives c y n

theorem Frame.survives (f : Frame A L a b) {n t : ℕ} (ht : n ≤ t + 1)
    (hne : greedyUnitFractionRem A ((a : ℚ) / b) t ≠ 0) : Survives a b n := by
  induction n generalizing A L a b t with
  | zero => trivial
  | succ n ih =>
    have ha := f.pos
    have hs := f.small
    have hf := f.fresh
    let k := (b + a - 1) / (2*a)
    let d := 2*k+1
    have hk : 2*a*k ≤ b + a - 1 := Nat.mul_div_le _ _
    have hr : (b+a-1) % (2*a) < 2*a := Nat.mod_lt _ (by omega)
    have ht' : (b+a-1) % (2*a) + 2*a*k = b+a-1 := Nat.mod_add_div _ _
    have hd : Odd d := ⟨k, rfl⟩
    have hm : a*d = 2*a*k + a := by dsimp [d]; ring
    have hL : L < d := lt_of_mul_lt_mul_left (by omega : a * L < a * d) (Nat.zero_le _)
    have hl : b < a*d := by
      by_contra! hle
      have hb : b = a*d := by omega
      have heq : (a : ℚ) / b = 1 / (d : ℚ) := by
        rw [hb, Nat.cast_mul]
        have hd0 : 0 < d := by omega
        field_simp
      apply hne
      rw [heq]
      exact greedy_one_step_above f.above hd hL t
    let c := a*d-b
    have hc : 0 < c := by dsimp [c]; omega
    have he : b+c = a*d := by dsimp [c]; omega
    have hb : c < 2*a := by omega
    refine ⟨c,b*d,⟨hc,hb,d,hd,he,rfl⟩,?_⟩
    obtain ⟨fn, _, _, step⟩ := f.advance hd he hc hb
    cases t with
    | zero =>
      have : n = 0 := by omega
      subst n
      trivial
    | succ t =>
      rw [step] at hne
      exact ih fn (by omega : n ≤ t+1) hne

inductive Walk (b : ℕ) : List ℕ → ℕ → ℕ → Prop where
  | start (a : ℕ) : Odd b → Walk b [] a b
  | push {w a x c y} : Walk b w a x → Edge a x c y → Walk b (a::w) c y

theorem Walk.odd {w x} (h : Walk b w a x) : Odd x := by
  induction h with
  | start _ hb => exact hb
  | push _ e ih =>
    obtain ⟨_, hd, _, rfl⟩ := e.choice
    exact ih.mul hd

end OddGreedy.Descent
