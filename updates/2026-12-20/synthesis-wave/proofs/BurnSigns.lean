import BurnFinal

/-!
# Local reciprocity at a change of class

The center test implies a Jacobi symbol on the odd part of the center.
A product of neighbor offsets equal to 15 forces the symbol modulo 15
to be positive. This is incompatible at two successive centers separated
by five in the transition from class one to class two modulo three.
-/

open OddAudit
namespace OddGreedy.Burn
variable {a b d g : ℕ → ℕ} {i x y z U : ℕ}

structure Center (x y z : ℕ) : Prop where
  left : x.Coprime y
  right : y.Coprime z
  div : ∃ d, Odd d ∧ 2*y ∣ x*d^2+z

theorem center (h : Trace a b d g) (h₁ : g i = 1) (h₂ : g (i+1) = 1) :
    Center (a i) (a (i+1)) (a (i+2)) := by
  have pair := R3.pair_of_steps (h.step i) (h.step (i+1))
  refine ⟨pair.left,pair.right,d i,(h.step i).on',?_⟩
  simpa only [h₁,h₂,mul_one,one_mul] using OddSynthesis.step_div h i

theorem Center.symbol (h : Center x y z) (hy : U ∣ y) {u v : ℤ}
    (hx : (x:ℤ) = y+u) (hz : (z:ℤ) = y+v) :
    jacobiSym (-(u*v)) U = 1 := by
  have cop : (x*z).Coprime U :=
    (Nat.coprime_mul_iff_left.mpr ⟨h.left,h.right.symm⟩).of_dvd_right hy
  have unit : Int.gcd (-((x*z : ℕ):ℤ)) U = 1 := by simpa only [Int.gcd,Int.natAbs_neg,Int.natAbs_natCast] using cop.gcd_eq_one
  have eq : jacobiSym (-(u*v)) U = jacobiSym (-((x*z : ℕ):ℤ)) U := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    have dv : (U:ℤ) ∣ (y:ℤ) := by exact_mod_cast hy
    rw [Nat.cast_mul,hx,hz,show -(((y:ℤ)+u)*(y+v)) - -(u*v) = (y:ℤ)*(-y-u-v) by ring]
    exact dvd_mul_of_dvd_left dv _
  rw [eq]
  rcases jacobiSym.eq_one_or_neg_one unit with yes|no
  · exact yes
  obtain ⟨p,_,hp,neg⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one no
  obtain ⟨d,_,div⟩ := h.div
  exact (ZMod.nonsquare_of_jacobiSym_eq_neg_one neg
    (by simpa using R3.square_at_center div (hp.trans hy))).elim

theorem Center.fifteen (h : Center x y z) (pos : 0 < y)
    (pattern : (x+3=y ∧ z+5=y) ∨ (x=y+5 ∧ z=y+3)) :
    jacobiSym (y:ℤ) 15 = 1 := by
  obtain ⟨f,U,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  have dv : U ∣ y := eq ▸ dvd_mul_left _ _
  have val : jacobiSym (-((15:ℕ):ℤ)) U = 1 := by
    rcases pattern with e|e
    · convert h.symbol dv (u := -3) (v := -5) (by omega) (by omega) using 2; norm_num
    · convert h.symbol dv (u := 5) (v := 3) (by omega) (by omega) using 2; norm_num
  have flip := R3.opposite_sign (by decide : 15%8=7) eq odd
  rw [val,jacobiSym.neg _ (by decide : Odd 15),
    ZMod.χ₄_nat_three_mod_four (by decide : 15%4=3)] at flip
  omega

theorem at_three (x : ℕ) (hx : ¬ 3 ∣ x) :
    jacobiSym (x:ℤ) 3 = if x%3 = 1 then 1 else -1 := by
  rw [jacobiSym.mod_left]
  rcases (show x%3=1 ∨ x%3=2 by omega) with h|h
  · rw [show (x:ℤ) % ((3:ℕ):ℤ) = 1 by omega,h]
    simp
  rw [show (x:ℤ) % ((3:ℕ):ℤ) = 2 by omega,h,jacobiSym.at_two (by decide : Odd 3),
    ZMod.χ₈_nat_eq_if_mod_eight]
  norm_num

theorem Center.five (h : Center x y z) (oy : Odd y)
    (one : y%3=1) (hx : x=y+1) (hz : z+5=y) : jacobiSym (y:ℤ) 15 = 1 := by
  have val := h.symbol (dvd_refl y) (u := 1) (v := -5) (by omega) (by omega)
  have pos : jacobiSym ((5:ℕ):ℤ) y = 1 := by norm_num at val ⊢; exact val
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 5%4=1) oy] at pos
  rw [show (15:ℕ)=3*5 by decide,jacobiSym.mul_right,at_three y (by omega),pos,one]
  simp

theorem incompatible {x y : ℕ} (hx : x%3=1) (hy : y%3=2) (eq : x=y+5)
    (sx : jacobiSym (x:ℤ) 15 = 1) (sy : jacobiSym (y:ℤ) 15 = 1) : False := by
  have same : jacobiSym (x:ℤ) 5 = jacobiSym (y:ℤ) 5 := by
    apply jacobiSym.mod_left'
    omega
  rw [show (15:ℕ)=3*5 by decide,jacobiSym.mul_right,at_three x (by omega),hx,same] at sx
  rw [show (15:ℕ)=3*5 by decide,jacobiSym.mul_right,at_three y (by omega),hy] at sy
  norm_num at sx sy
  omega

theorem Center.mod_four (h : Center x y z) (ey : y%2=0) :
    (x+z)%4=0 ∧ (4 ∣ y → (x+z)%8=0) := by
  obtain ⟨d,odd,hd⟩ := h.div
  have sq : d^2%8 = 1 := by
    have := Nat.odd_iff.mp odd
    rw [Nat.pow_mod]
    rcases (show d%8=1 ∨ d%8=3 ∨ d%8=5 ∨ d%8=7 by omega) with t|t|t|t <;> rw [t]
  constructor
  · have hh := Nat.mod_eq_zero_of_dvd ((show 4 ∣ 2*y by omega).trans hd)
    rw [Nat.add_mod,Nat.mul_mod,show d^2%4=1 by omega,mul_one,Nat.mod_mod] at hh
    rwa [Nat.add_mod]
  intro div
  have hh := Nat.mod_eq_zero_of_dvd ((show 8 ∣ 2*y by omega).trans hd)
  rw [Nat.add_mod,Nat.mul_mod,sq,mul_one,Nat.mod_mod] at hh
  rwa [Nat.add_mod]

theorem Center.neg_three (h : Center x y z) (ey : y%2=0) (hy : ¬ 3 ∣ y)
    (shift : (x=y+3 ∧ z=y+1) ∨ (x=y+1 ∧ z=y+3)) : y%12=2 := by
  have four : y%4=2 := by
    have := (h.mod_four ey).2
    by_contra ne
    have := this (by omega)
    omega
  let U := y/2
  have eq : y=2*U := by unfold U; omega
  have odd := Nat.odd_iff.mpr (show U%2=1 by omega)
  have dv : U ∣ y := eq ▸ dvd_mul_left _ _
  have val : jacobiSym (-((3:ℕ):ℤ)) U = 1 := by
    rcases shift with e|e
    · convert h.symbol dv (u := 3) (v := 1) (by omega) (by omega) using 2; norm_num
    · convert h.symbol dv (u := 1) (v := 3) (by omega) (by omega) using 2; norm_num
  have sym : jacobiSym (U:ℤ) 3 = 1 := by
    rw [jacobiSym.neg _ odd] at val
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp odd) with e|e
    · rwa [ZMod.χ₄_nat_one_mod_four e,one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) e] at val
    rw [ZMod.χ₄_nat_three_mod_four e,
      jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 3%4=3) e] at val
    omega
  rw [at_three U (fun e => hy (e.trans dv))] at sym
  split at sym <;> omega

end OddGreedy.Burn
