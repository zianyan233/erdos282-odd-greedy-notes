import R3Pair

/-!
# A quadratic reciprocity obstruction for two pairs of steps

If one even center is a multiple of four, the product of its odd neighbors
is seven modulo eight. When all four steps have cancellation one, the two
products of neighbors cannot each be supported on the other center.
-/

namespace OddGreedy.R3

/-- The two negative Jacobi symbols have opposite signs. The power of two
on the second side can be arbitrarily large. -/
theorem opposite_sign {D F U f : ℕ} (hD : D % 8 = 7)
    (hF : F = 2^f * U) (hU : Odd U) :
    jacobiSym (-(F : ℤ)) D = -jacobiSym (-(D : ℤ)) U := by
  have hDo : Odd D := Nat.odd_iff.mpr (by omega)
  have hD4 : D % 4 = 3 := by omega
  have h2 : jacobiSym 2 D = 1 := by
    rw [jacobiSym.at_two hDo, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hD, Nat.odd_iff.mp hDo]
  rw [hF, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.neg _ hDo,
    ZMod.χ₄_nat_three_mod_four hD4, jacobiSym.mul_left, jacobiSym.pow_left, h2,
    one_pow, one_mul, neg_one_mul, jacobiSym.neg _ hU]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hU) with hu | hu
  · rw [ZMod.χ₄_nat_one_mod_four hu, one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four hu hDo]
  · rw [ZMod.χ₄_nat_three_mod_four hu, neg_one_mul,
        jacobiSym.quadratic_reciprocity_three_mod_four hu hD4]

private theorem symbol_of_squares {D U : ℕ} (hc : D.Coprime U)
    (hs : ∀ p : ℕ, p.Prime → p ∣ U → IsSquare (-(D : ZMod p))) :
    jacobiSym (-(D : ℤ)) U = 1 := by
  have h : Int.gcd (-(D : ℤ)) U = 1 := by
    simpa [Int.gcd] using hc.gcd_eq_one
  rcases jacobiSym.eq_one_or_neg_one h with ht | ht
  · exact ht
  obtain ⟨p,hp,hpu,he⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one ht
  exact (ZMod.nonsquare_of_jacobiSym_eq_neg_one he (by simpa using hs p hp hpu)).elim

/-- Primewise square tests are incompatible under the sign condition. -/
theorem no_mutual_squares {D F : ℕ} (hD : D % 8 = 7) (hF : 0 < F)
    (hc : D.Coprime F)
    (h₁ : ∀ p : ℕ, p.Prime → p ∣ F → IsSquare (-(D : ZMod p)))
    (h₂ : ∀ p : ℕ, p.Prime → p ∣ D → IsSquare (-(F : ZMod p))) : False := by
  obtain ⟨f,U,hU,hFU⟩ := Nat.exists_eq_two_pow_mul_odd hF.ne'
  have hUF : U ∣ F := hFU ▸ dvd_mul_left U (2 ^ f)
  have h := opposite_sign hD hFU hU
  rw [symbol_of_squares hc.symm h₂,
    symbol_of_squares (hc.of_dvd_right hUF) (fun p hp hu => h₁ p hp (hu.trans hUF))] at h
  omega

/-- A pair with cancellation one forces a square at every divisor of the center. -/
theorem square_at_center {A E C d p : ℕ} (h : 2*E ∣ A*d^2+C) (hp : p ∣ E) :
    IsSquare (-((A*C : ℕ) : ZMod p)) := by
  have hd := hp.trans ((dvd_mul_left E 2).trans h)
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  refine ⟨(A : ZMod p) * d, ?_⟩
  push_cast at hz ⊢
  linear_combination -(A : ZMod p) * hz

private theorem odd_square {n : ℕ} (ho : Odd n) : n^2 % 8 = 1 := by
  have := Nat.odd_iff.mp ho
  rw [Nat.pow_mod]
  rcases (show n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 by omega) with h|h|h|h <;>
    rw [h]

/-- A clean pair around a multiple of four has product seven modulo eight. -/
theorem seven_of_pair {A E C d : ℕ} (hE : 4 ∣ E) (hA : A.Coprime E)
    (hd : Odd d) (h : 2*E ∣ A*d^2+C) : A*C % 8 = 7 := by
  have ha : Odd A := by
    apply Nat.not_even_iff_odd.mp
    intro he
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) he.two_dvd
      ((show 2 ∣ 4 by decide).trans hE) hA
  have h8 : 8 ∣ 2*E := Nat.mul_dvd_mul (dvd_refl 2) hE
  have hm := Nat.mod_eq_zero_of_dvd (h8.trans h)
  rw [Nat.add_mod, Nat.mul_mod, odd_square hd, mul_one, Nat.mod_mod] at hm
  have := Nat.odd_iff.mp ha
  rw [Nat.mul_mod]
  rcases (show A%8=1 ∨ A%8=3 ∨ A%8=5 ∨ A%8=7 by omega) with t|t|t|t <;>
    rw [t] <;> omega

/-- Two clean pairs, possibly far apart, cannot have both indicated inclusions
of the prime divisors of the two products of neighbors. -/
theorem Pair.no_mutual_support {A E C B O G : ℕ}
    (H : Pair A E C) (K : Pair B O G) (hE : 4 ∣ E) (hF : 0 < B*G)
    (h : ∃ d : ℕ, Odd d ∧ 2*E ∣ A*d^2+C) (k : ∃ d : ℕ, Odd d ∧ 2*O ∣ B*d^2+G)
    (h₁ : ∀ p : ℕ, p.Prime → p ∣ B*G → p ∣ E)
    (h₂ : ∀ p : ℕ, p.Prime → p ∣ A*C → p ∣ O) : False := by
  obtain ⟨d,hd,he⟩ := h
  obtain ⟨e,_,ho⟩ := k
  have hc : (A*C).Coprime (B*G) := by
    refine Nat.coprime_of_dvd fun p hp hAC hBG => ?_
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hBG (h₂ p hp hAC)
      (Nat.coprime_mul_iff_left.mpr ⟨K.left, K.right.symm⟩)
  exact no_mutual_squares (seven_of_pair hE H.left hd he) hF hc
    (fun p hp hBG => square_at_center he (h₁ p hp hBG))
    (fun p hp hAC => square_at_center ho (h₂ p hp hAC))

end OddGreedy.R3

#print axioms OddGreedy.R3.opposite_sign
#print axioms OddGreedy.R3.no_mutual_squares
#print axioms OddGreedy.R3.square_at_center
#print axioms OddGreedy.R3.seven_of_pair
#print axioms OddGreedy.R3.Pair.no_mutual_support
