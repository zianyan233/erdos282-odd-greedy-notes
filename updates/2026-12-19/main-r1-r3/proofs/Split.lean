import FormalConjectures.ErdosProblems.«282»

/-!
# Two independent nonsquares at phase one of the eight-cycle

The hypotheses are the finite congruences on earlier divisors from the
cycle and the two normalizations of the known quadratic split.
-/

namespace OddGreedy.Split

variable {x y z w u v : ℕ}

private theorem ja (h₈ : x%8 = 3) (h₁₁ : x%11 = 4 ∨ x%11 = 5) :
    jacobiSym 44 x = -1 := by
  have ho := Nat.odd_iff.mpr (show x%2=1 by omega)
  rw [show (44:ℤ) = 4*(11:ℕ) by decide, jacobiSym.mul_left, jacobiSym.at_four ho,
      one_mul, jacobiSym.mod_right' 11 ho]
  have h : x % (4*11) = 15 ∨ x % (4*11) = 27 := by omega
  rcases h with h|h <;> rw [h] <;> norm_num

private theorem jb (h₈ : y%8 = 5) (h₁₁ : y%11 = 9) :
    jacobiSym 22 y = -1 := by
  have ho := Nat.odd_iff.mpr (show y%2=1 by omega)
  have h : y % (4*22) = 53 := by omega
  rw [show (22:ℤ) = (22:ℕ) by decide, jacobiSym.mod_right' 22 ho, h]
  norm_num

private theorem jc (h₈ : w%8 = 3 ∨ w%8 = 5) :
    jacobiSym 2 w = -1 := by
  have ho := Nat.odd_iff.mpr (show w%2=1 by omega)
  rw [show (2:ℤ) = (2:ℕ) by decide, jacobiSym.mod_right' 2 ho]
  rcases h₈ with h|h <;> rw [show 4*2=8 by decide,h] <;> norm_num

theorem label_mod_eight {d : ℕ} (he : x*d = y)
    (h : ((x%8 = 1 ∨ x%8 = 7) ∧ (y%8 = 3 ∨ y%8 = 5)) ∨
         ((y%8 = 1 ∨ y%8 = 7) ∧ (x%8 = 3 ∨ x%8 = 5))) :
    (d%8 = 3 ∨ d%8 = 5) ∧ ¬IsSquare d := by
  have ht : d%8 = 3 ∨ d%8 = 5 := by
    have hm := congrArg (fun t => t%8) he
    change (x*d)%8 = y%8 at hm
    rw [Nat.mul_mod] at hm
    rcases h with ⟨hx|hx,hy⟩ | ⟨hy,hx|hx⟩ <;> rw [hx] at hm <;> omega
  refine ⟨ht, ?_⟩
  rintro ⟨k,hk⟩
  have hp : ∀ t < 8, (t*t)%8 ≠ 3 ∧ (t*t)%8 ≠ 5 := by
    intro t ht'
    interval_cases t <;> decide
  rw [hk, Nat.mul_mod] at ht
  exact ht.elim (hp _ (Nat.mod_lt k (by decide))).1 (hp _ (Nat.mod_lt k (by decide))).2

private theorem unit26 (ho : Odd x) (h : ¬13 ∣ x) : IsUnit (26 : ZMod x) := by
  have he := (Nat.coprime_two_left.mpr ho).mul_left
    ((show Nat.Prime 13 by decide).coprime_iff_not_dvd.mpr h)
  simpa using (ZMod.isUnit_iff_coprime _ x).mpr he

private theorem unit52 (ho : Odd x) (h : ¬13 ∣ x) : IsUnit (52 : ZMod x) := by
  have h₂ : IsUnit (2 : ZMod x) := by
    simpa using (ZMod.isUnit_iff_coprime _ x).mpr (Nat.coprime_two_left.mpr ho)
  rw [show (52:ZMod x) = 2*26 by ring]
  exact h₂.mul (unit26 ho h)

/-- Here x and y are preceding phase-two and phase-four denominators,
z the phase-seven denominator, w the label from that phase. -/
theorem factors_nonsquare (hx : x%8 = 3) (hx' : x%11 = 4 ∨ x%11 = 5)
    (hy : y%8 = 5) (hy' : y%11 = 9) (hw : w%8 = 3 ∨ w%8 = 5)
    (h13x : ¬13 ∣ x) (h13y : ¬13 ∣ y) (h13w : ¬13 ∣ w)
    (hxz : x ∣ z) (hyz : y ∣ z) (hwz : z+8 = 13*w)
    (hf : (z^2+104 = 286*u+5*z ∧ z^2+21*z+208 = 52*v) ∨
          (z^2+104 = 572*u+5*z ∧ z^2+21*z+208 = 26*v)) :
    ¬IsSquare u ∧ ¬IsSquare v := by
  have hox := Nat.odd_iff.mpr (show x%2=1 by omega)
  have hoy := Nat.odd_iff.mpr (show y%2=1 by omega)
  have how := Nat.odd_iff.mpr (show w%2=1 by omega)
  have hzx := (ZMod.natCast_eq_zero_iff z x).mpr hxz
  have hzy := (ZMod.natCast_eq_zero_iff z y).mpr hyz
  rcases hf with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · constructor
    · rintro ⟨k,rfl⟩
      have he := congrArg (fun t : ℕ => (t : ZMod x)) hu
      push_cast at he
      rw [hzx] at he
      apply ZMod.nonsquare_of_jacobiSym_eq_neg_one (ja hx hx')
      refine ⟨11*(k : ZMod x),?_⟩
      push_cast
      apply (unit26 hox h13x).mul_left_cancel
      linear_combination 11 * he
    · rintro ⟨k,rfl⟩
      have hzw := congrArg (fun t : ℕ => (t : ZMod w)) hwz
      push_cast at hzw
      rw [ZMod.natCast_self,mul_zero] at hzw
      have he := congrArg (fun t : ℕ => (t : ZMod w)) hv
      push_cast at he
      rw [eq_neg_of_add_eq_zero_left hzw] at he
      apply ZMod.nonsquare_of_jacobiSym_eq_neg_one (jc hw)
      refine ⟨(k : ZMod w),?_⟩
      push_cast
      apply (unit52 how h13w).mul_left_cancel
      linear_combination he
  · constructor
    · rintro ⟨k,rfl⟩
      have he := congrArg (fun t : ℕ => (t : ZMod y)) hu
      push_cast at he
      rw [hzy] at he
      apply ZMod.nonsquare_of_jacobiSym_eq_neg_one (jb hy hy')
      refine ⟨11*(k : ZMod y),?_⟩
      push_cast
      apply (unit52 hoy h13y).mul_left_cancel
      linear_combination 11 * he
    · rintro ⟨k,rfl⟩
      have he := congrArg (fun t : ℕ => (t : ZMod y)) hv
      push_cast at he
      rw [hzy] at he
      have h8 : jacobiSym 8 y = -1 := by
        rw [show (8:ℤ) = 4*2 by decide, jacobiSym.mul_left, jacobiSym.at_four hoy,
          one_mul, jc (Or.inr hy)]
      apply ZMod.nonsquare_of_jacobiSym_eq_neg_one h8
      refine ⟨(k : ZMod y),?_⟩
      push_cast
      apply (unit26 hoy h13y).mul_left_cancel
      linear_combination he

end OddGreedy.Split
#print axioms OddGreedy.Split.label_mod_eight
#print axioms OddGreedy.Split.factors_nonsquare
