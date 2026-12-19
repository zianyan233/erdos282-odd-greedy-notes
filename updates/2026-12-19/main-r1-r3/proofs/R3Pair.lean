import UpstreamSource

/-!
# Two neighboring steps of the reduced odd greedy recursion

Both cancellations remain explicit until the size bounds on the two
jumps force them to be one. This allows arbitrary cancellations elsewhere.
-/

namespace OddGreedy.R3

/-- Numerator relations obtained by eliminating the intermediate denominator. -/
structure Pair (a c e : ℕ) : Prop where
  left : a.Coprime c
  right : c.Coprime e
  cong : ∃ g h : ℕ, Odd g ∧ Odd h ∧ g*c < 2*a ∧ h*e < 2*c ∧
    a.Coprime g ∧ c.Coprime h ∧ (∃ d : ℕ, Odd d ∧ 2*c*g ∣ a*d^2+g*h*e)

theorem pair_of_steps {a b c B e C d D g h : ℕ}
    (s : Forced.Step a b c B d g) (t : Forced.Step c B e C D h) : Pair a c e := by
  obtain ⟨hg,hc⟩ := Nat.coprime_mul_iff_right.mp s.reduced
  obtain ⟨hh,he⟩ := Nat.coprime_mul_iff_right.mp t.reduced
  refine ⟨hc,he,g,h,s.odd.1,t.odd.1,s.gap,t.gap,hg,hh,d,s.on',?_⟩
  have hid : a*d^2 + g*h*e = (d+D)*c*g := by
    calc
      _ = (a*d)*d + g*h*e := by ring
      _ = g*(B+h*e)+g*c*d := by rw [s.eq,add_mul,s.eq']; ring
      _ = _ := by rw [← t.eq]; ring
  rw [hid]
  exact Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (even_iff_two_dvd.mp (s.on'.add_odd t.on')) (dvd_refl c)) (dvd_refl g)

private theorem no_cancel {g a c : ℕ} (hg : Odd g) (hlt : g*c < 2*a)
    (h : 2*a ≤ 3*c) : g = 1 := by
  have hodd := Nat.odd_iff.mp hg
  by_contra hn
  have hle := Nat.mul_le_mul_right c (show 3 ≤ g by omega)
  omega

theorem Pair.pure {a c e : ℕ} (H : Pair a c e) (h1 : 2*a ≤ 3*c) (h2 : 2*c ≤ 3*e) :
    ∃ d : ℕ, Odd d ∧ 2*c ∣ a*d^2+e := by
  obtain ⟨g,h,hg,hh,hg',hh',_,_,d,hd,hdv⟩ := H.cong
  rw [no_cancel hg hg' h1,no_cancel hh hh' h2,mul_one,mul_one,one_mul] at hdv
  exact ⟨d,hd,hdv⟩

theorem Pair.equal_even {a c : ℕ} (H : Pair a c a) (_ha : 2 ≤ a) (_hc : 2 ≤ c)
    (ho : Odd c) (h1 : 2*a ≤ 3*c) (h2 : 2*c ≤ 3*a) : c%4=1 := by
  obtain ⟨d,_,hd⟩ := H.pure h1 h2
  have hdv : c ∣ d^2+1 := by
    apply H.left.symm.dvd_of_dvd_mul_left
    rw [mul_add,mul_one]
    exact (dvd_mul_left c 2).trans hd
  by_contra hn
  have := Nat.odd_iff.mp ho
  have h4 : 4*1 ∣ c+1 := by omega
  have hz := (ZMod.natCast_eq_zero_iff _ c).mpr hdv
  push_cast at hz
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one (Crossing.negative_symbol (by decide) h4)
  refine ⟨(d : ZMod c),?_⟩
  push_cast
  linear_combination -hz

theorem Pair.even_middle {a c e : ℕ} (H : Pair a c e) (_ha : 2 ≤ a) (_hc : 2 ≤ c)
    (_he : 2 ≤ e) (ho : Even c) (h1 : 2*a ≤ 3*c) (h2 : 2*c ≤ 3*e) : (a+e)%4=0 := by
  obtain ⟨d,hd,hdv⟩ := H.pure h1 h2
  have h4 : 4 ∣ 2*c := Nat.mul_dvd_mul (dvd_refl 2) (even_iff_two_dvd.mp ho)
  have hm := Nat.mod_eq_zero_of_dvd (h4.trans hdv)
  rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod] at hm
  have := Nat.odd_iff.mp hd
  rcases (show d%4=1 ∨ d%4=3 by omega) with ht|ht <;>
    rw [ht] at hm <;> norm_num at hm <;> omega

end OddGreedy.R3

#print axioms OddGreedy.R3.pair_of_steps
#print axioms OddGreedy.R3.Pair.pure
#print axioms OddGreedy.R3.Pair.equal_even
#print axioms OddGreedy.R3.Pair.even_middle
