import FormalConjectures.ErdosProblems.«282»

/-!
# Collisions of slopes on a binary residue tree

This file proves the finite estimate underlying (6) in INTERSECTION.md.
It takes binary separation and the relative divided-difference data as
hypotheses. The analytic construction of those data, the digit Fourier
moment and the ceiling graph are separate paper arguments.
-/

namespace OddGreedy.Intersection

open Finset

/-- The outer words are numbered with the innermost bit least significant.
These two words have exactly l common final letters. -/
def LastDifference (l u t : ℕ) : Prop :=
  u % 2^l = t % 2^l ∧ u % 2^(l+1) ≠ t % 2^(l+1)

/-- Finite data in the reflected comparison. The two outer words have
preceding normalized derivatives a,b at the first input. Reflection puts
a plus sign in the difference of the two slopes. At the second input the
relative increments are p*z*(κ+r*p) and -p*z*(κ+s*p). Here z is the
difference of the branch values and gap is the difference of the middle
inputs. The common factors of the slopes at the two inputs are L and M. -/
def Reflected (p : ℤ) (m l : ℕ) (gap diff₀ diff₁ : ℤ) : Prop :=
  ∃ a b L M κ r s z w : ℤ,
    IsCoprime p a ∧ IsCoprime p L ∧ IsCoprime p M ∧
    IsCoprime p κ ∧ IsCoprime p w ∧
    p^m ∣ z - p^(l+1) * gap * w ∧
    p^m ∣ diff₀ - L * (a+b) ∧
    p^m ∣ diff₁ - M * (a+b + p*z*((κ+r*p)*a - (κ+s*p)*b))

variable {p : ℤ} {m l k u t : ℕ}

/-- Two collisions force congruent middle inputs at the predicted depth.
The factor 2 in the calculation is the gain from opposite signs. -/
theorem Reflected.close {gap diff₀ diff₁ : ℤ}
    (h : Reflected p m l gap diff₀ diff₁)
    (hp : p ≠ 0) (hodd : IsCoprime p 2)
    (h₀ : p^m ∣ diff₀) (h₁ : p^m ∣ diff₁) :
    p^(m-(l+2)) ∣ gap := by
  obtain ⟨a,b,L,M,κ,r,s,z,w,ha,hL,hM,hκ,hw,hz,he₀,he₁⟩ := h
  have hab : p^m ∣ a+b := by
    apply hL.pow_left.dvd_of_dvd_mul_left
    simpa only [sub_sub_cancel] using dvd_sub h₀ he₀
  have hboth : p^m ∣ a+b + p*z*((κ+r*p)*a - (κ+s*p)*b) := by
    apply hM.pow_left.dvd_of_dvd_mul_left
    simpa only [sub_sub_cancel] using dvd_sub h₁ he₁
  have hstep : p^m ∣ p*z*((κ+r*p)*a - (κ+s*p)*b) := by
    simpa only [add_sub_cancel_left] using dvd_sub hboth hab
  have hunit : IsCoprime (p^m) ((2*κ+(r+s)*p)*a) :=
    (((hodd.mul_right hκ).add_mul_right_right (r+s)).mul_right ha).pow_left
  have hscaled : p^m ∣ p*z := by
    apply hunit.dvd_of_dvd_mul_right
    convert dvd_add hstep (dvd_mul_of_dvd_left hab (p*z*(κ+s*p))) using 1
    ring
  have hlast : p^m ∣ p^(l+2)*gap := by
    apply hw.pow_left.dvd_of_dvd_mul_right
    convert dvd_sub hscaled (dvd_mul_of_dvd_left hz p) using 1
    ring
  by_cases hl : l+2 ≤ m
  · rw [← pow_sub_mul_pow p hl, mul_comm _ (p^(l+2))] at hlast
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp)).mp hlast
  · simp [Nat.sub_eq_zero_of_le (by omega : m ≤ l+2)]

/-- Each middle word in one prefix class is determined by its quotient. -/
theorem one_prefix (s : Finset ℕ) (hs : s ⊆ range (2^m)) (hk : k ≤ m)
    (h : ∀ i ∈ s, ∀ j ∈ s, i % 2^k = j % 2^k) :
    s.card ≤ 2^(m-k) := by
  rw [← card_range (2^(m-k))]
  apply card_le_card_of_injOn (fun i => i / 2^k)
  · intro i hi
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^k), Nat.pow_sub_mul_pow 2 hk]
    exact mem_range.mp (hs hi)
  · intro i hi j hj heq
    change i / 2^k = j / 2^k at heq
    calc
      i = i % 2^k + 2^k * (i / 2^k) := (Nat.mod_add_div _ _).symm
      _ = j := by rw [h i hi j hj, heq, Nat.mod_add_div]

theorem last_difference (hu : u < 2^m) (ht : t < 2^m) (hne : u ≠ t) :
    ∃ l < m, LastDifference l u t := by
  have diff : u % 2^m ≠ t % 2^m := by
    rwa [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt ht]
  have hex : ∃ j : ℕ, u % 2^j ≠ t % 2^j := ⟨m,diff⟩
  have htop := Nat.find_min' hex diff
  have hspec := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra! h
    simp [show Nat.find hex = 0 by omega, Nat.mod_one] at hspec
  refine ⟨Nat.find hex-1, by omega, ?_, ?_⟩
  · exact not_not.mp (Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex))
  · rwa [Nat.sub_add_cancel hpos]

/-- The words v are numbered with the outermost bit least significant.
If a tree has two distinct children over each parent, agreement of its
values at depth k forces agreement of the first k bits. -/
def Separated (p : ℤ) (m : ℕ) (y : ℕ → ℤ) : Prop :=
  ∀ v < 2^m, ∀ w < 2^m, ∀ k ≤ m, p^k ∣ y v - y w → v % 2^k = w % 2^k

/-- For one pair of outer words count agreeing middle words. -/
def hits (p : ℤ) (m : ℕ) (c : ℕ → ℕ → ℤ) (u t : ℕ) : Finset ℕ :=
  (range (2^m)).filter fun v => p^m ∣ c u v - c t v

/-- Only pairs with at least three digits remaining in the comparison
need the reflected data. The others have a trivial bound. -/
def HasReflection (p : ℤ) (m : ℕ) (y : ℕ → ℤ) (c : ℕ → ℕ → ℤ) : Prop :=
  ∀ u < 2^m, ∀ t < 2^m, ∀ l, l+2 < m → LastDifference l u t →
    ∀ v < 2^m, ∀ w < 2^m,
      Reflected p m l (y w - y v) (c u v - c t v) (c u w - c t w)

variable {y : ℕ → ℤ} {c : ℕ → ℕ → ℤ}

theorem hits_bound (hp : p ≠ 0) (hodd : IsCoprime p 2)
    (hy : Separated p m y) (hc : HasReflection p m y c)
    (hu : u < 2^m) (ht : t < 2^m) (hl : LastDifference l u t) :
    (hits p m c u t).card ≤ 2^(l+2) := by
  have hsub : hits p m c u t ⊆ range (2^m) := filter_subset _ _
  by_cases hs : l+2 < m
  · have hle : m - (l+2) ≤ m := by omega
    refine (one_prefix _ hsub hle ?_).trans (Nat.pow_le_pow_right (by decide) (by omega))
    intro v hv w hw
    obtain ⟨hv', h₀⟩ := mem_filter.mp hv
    obtain ⟨hw', h₁⟩ := mem_filter.mp hw
    have hv'' := mem_range.mp hv'
    have hw'' := mem_range.mp hw'
    exact (hy w hw'' v hv'' _ hle
      ((hc u hu t ht l hs hl v hv'' w hw'').close hp hodd h₀ h₁)).symm
  · exact (card_le_card hsub).trans (by
      rw [card_range]
      exact Nat.pow_le_pow_right (by decide) (by omega))

theorem fixed_outer (hp : p ≠ 0) (hodd : IsCoprime p 2)
    (hy : Separated p m y) (hc : HasReflection p m y c) (hu : u < 2^m) :
    (∑ t ∈ range (2^m), (hits p m c u t).card) ≤ (m+1)*2^(m+2) := by
  calc
    _ ≤ ∑ t ∈ range (2^m), ∑ l ∈ range (m+1),
        if u % 2^l = t % 2^l then (2:ℕ)^(l+2) else 0 := by
      refine sum_le_sum fun t ht => ?_
      by_cases he : u = t
      · refine le_trans ?_ (single_le_sum (f := fun l =>
          if u % 2^l = t % 2^l then (2:ℕ)^(l+2) else 0)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self m)))
        rw [if_pos (by rw [he])]
        exact (card_le_card (show hits p m c u t ⊆ range (2^m) from
          filter_subset _ _)).trans (by
            rw [card_range]
            exact Nat.pow_le_pow_right (by decide) (by omega))
      · obtain ⟨l,hl,hlt⟩ := last_difference hu (mem_range.mp ht) he
        refine le_trans ?_ (single_le_sum (f := fun l =>
          if u % 2^l = t % 2^l then (2:ℕ)^(l+2) else 0)
          (fun _ _ => Nat.zero_le _) (mem_range.mpr (show l < m+1 by omega)))
        rw [if_pos hlt.1]
        exact hits_bound hp hodd hy hc hu (mem_range.mp ht) hlt
    _ ≤ ∑ _l ∈ range (m+1), (2:ℕ)^(m+2) := by
      rw [sum_comm]
      refine sum_le_sum fun l hl => ?_
      have hl' : l ≤ m := by simpa using (mem_range.mp hl)
      rw [← sum_filter, sum_const, smul_eq_mul]
      have hcard : ((range (2^m)).filter fun t => u % 2^l = t % 2^l).card ≤ 2^(m-l) := by
        apply one_prefix _ (filter_subset _ _) hl'
        intro i hi j hj
        exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
      refine (Nat.mul_le_mul_right _ hcard).trans_eq ?_
      rw [← pow_add, show m-l+(l+2) = m+2 by omega]
    _ = _ := by simp

/-- Unnormalized conditional second moment for balanced binary blocks.
Dividing by 2^(3m) gives a collision probability at most 4(m+1)/2^m.
This is a finite implication from the stated reflected secant data. -/
theorem collision_count (hp : p ≠ 0) (hodd : IsCoprime p 2)
    (hy : Separated p m y) (hc : HasReflection p m y c) :
    (∑ u ∈ range (2^m), ∑ t ∈ range (2^m), (hits p m c u t).card)
      ≤ 4*(m+1)*2^(2*m) := by
  calc
    _ ≤ ∑ _u ∈ range (2^m), (m+1)*2^(m+2) :=
      sum_le_sum fun _ hu => fixed_outer hp hodd hy hc (mem_range.mp hu)
    _ = _ := by
      rw [sum_const, card_range, smul_eq_mul, pow_add, pow_mul']
      ring

/-- The slope count over the actual residue ring at 13. -/
theorem collision13 (hy : Separated 13 m y) (hc : HasReflection 13 m y c) :
    (∑ u ∈ range (2^m), ∑ t ∈ range (2^m),
      ((range (2^m)).filter fun v => (c u v : ZMod (13^m)) = (c t v : ZMod (13^m))).card)
      ≤ 4*(m+1)*2^(2*m) := by
  have hodd : IsCoprime (13 : ℤ) 2 := ⟨1, -6, by norm_num⟩
  refine le_trans (le_of_eq ?_) (collision_count (by norm_num) hodd hy hc)
  refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => ?_
  congr 1
  ext v
  simp only [hits, mem_filter]
  rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
  norm_num

#print axioms Reflected.close
#print axioms hits_bound
#print axioms collision_count
#print axioms collision13

end OddGreedy.Intersection
