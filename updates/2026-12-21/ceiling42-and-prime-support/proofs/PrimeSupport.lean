import WheelTail
import Exclusion

/-!
# Prime support of every passing word with a positive eventual period

All conclusions concern the reduced letters of the actual test. The
starting point may be any index from which the period holds.
-/

namespace OddGreedy.PowerTest
open Period

variable {a : ℕ → ℕ} {t : ℝ} {s p : ℕ}

/-- Two odd prime divisors occur to odd powers in odd letters of the
specified block. One is in the class three modulo four. -/
def TwoOddPrimes (u : ℕ → ℕ) (N : ℕ) : Prop :=
  ∃ i j q r, N ≤ i ∧ i < N+8 ∧ N ≤ j ∧ j < N+8 ∧
    u i % 4 = 3 ∧ u j % 4 = 1 ∧
    Nat.Prime q ∧ Odd q ∧ q % 4 = 3 ∧ q ∣ u i ∧ Odd ((u i).factorization q) ∧
    Nat.Prime r ∧ Odd r ∧ r ≠ q ∧ r ∣ u j ∧ Odd ((u j).factorization r)

lemma two_of_wheel {u : ℕ → ℕ} (hw : Wheel (fun i => u (s+i))) {N : ℕ} (hn : s ≤ N) :
    TwoOddPrimes u N := by
  obtain ⟨i,j,q,r,hi,hi',hj,hj',⟨h3,_⟩,⟨h1,_⟩,hq,hq3,hqd,hqe,hr,hrq,hrd,hre,_⟩ :=
    hw.support (N-s)
  change u (s+j) % 4 = 1 at h1
  have hor : Odd r := (show Odd (u (s+j)) from Nat.odd_iff.mpr (by omega)).of_dvd_nat hrd
  exact ⟨s+i,s+j,q,r,by omega,by omega,by omega,by omega,h3,h1,hq,
    Nat.odd_iff.mpr (by omega),hq3,hqd,hqe,hr,hor,hrq,hrd,hre⟩

/-- Each of the four possible odd-letter residue and sign pairs occurs
exactly once in every block of eight. -/
theorem test_period_signs (ha : Word a) (ht : Test a t) (hp : 0 < p)
    (per : ∀ i ≥ s, a (i+p) = a i) {N : ℕ} (hN : s ≤ N)
    {c : ℕ} (hc : c = 1 ∨ c = 3) {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∃! i, N ≤ i ∧ i < N+8 ∧ Phase (primitiveSymbol a) i c e := by
  let u := primitiveSymbol a
  have hw : Wheel (fun i => u (N+i)) :=
    periodic_wheel ha ht hp (s := N) (fun i hi => per i (hN.trans hi))
  obtain ⟨i,⟨_,hi,h⟩,hu⟩ := hw.exact_phase 0 hc he
  refine ⟨N+i,⟨by omega,by omega,?_⟩,?_⟩
  · change Phase u (N+i) c e
    unfold Phase
    rw [Nat.add_assoc]
    exact h
  rintro j ⟨hj,hj',hj''⟩
  have hh : Phase (fun i => u (N+i)) (j-N) c e := by
    change u (N+(j-N)) % 4 = c ∧ sign (u (N+(j-N))) (u (N+(j-N+1))) = e
    rw [← Nat.add_assoc,Nat.add_sub_of_le hj]
    exact hj''
  have := hu (j-N) ⟨by omega,by omega,hh⟩
  omega

theorem test_period_support (ha : Word a) (ht : Test a t) (hp : 0 < p)
    (per : ∀ i ≥ s, a (i+p) = a i) :
    ∀ N ≥ s, TwoOddPrimes (primitiveSymbol a) N :=
  fun _ hn => two_of_wheel (periodic_wheel ha ht hp per) hn

theorem test_period_eight_support (ha : Word a) (ht : Test a t)
    (per : ∀ i ≥ s, a (i+8) = a i) : ∀ N ≥ s, TwoOddPrimes (primitiveSymbol a) N :=
  test_period_support ha ht (by decide : 0 < 8) per

theorem test_recurrent_support (ha : Word a) (ht : Test a t) {B : ℕ}
    (visits : ∀ N, ∃ i ≥ N, a i ≤ B) :
    ∃ s, ∀ N ≥ s, TwoOddPrimes (primitiveSymbol a) N := by
  obtain ⟨s,hw⟩ := recurrent_wheel ha ht visits
  exact ⟨s,fun _ hn => two_of_wheel hw hn⟩

/-- Even on just one eight-step interval, support in {2,q} is impossible.
The case q = 2 covers purely dyadic support. -/
theorem no_test_single_odd (ha : Word a) (hp : 0 < p)
    (per : ∀ i ≥ s, a (i+p) = a i) {N q : ℕ} (hn : s ≤ N)
    (only : ∀ i, N ≤ i → i < N+8 → ∀ r, Nat.Prime r → r ∣ primitiveSymbol a i →
      r = 2 ∨ r = q) : ∀ t : ℝ, ¬ Test a t := by
  intro t ht
  obtain ⟨i,j,r,l,il,ir,jl,jr,_,_,hr,hor,_,hdr,_,hl,hol,hne,hdl,_⟩ :=
    test_period_support ha ht hp per N hn
  have er := (only i il ir r hr hdr).resolve_left (by have := Nat.odd_iff.mp hor; omega)
  have el := (only j jl jr l hl hdl).resolve_left (by have := Nat.odd_iff.mp hol; omega)
  exact hne (el.trans er.symm)

/-- Single-odd-prime support in the explicit prime-power form. -/
theorem no_test_two_powers (ha : Word a) (hp : 0 < p)
    (per : ∀ i ≥ s, a (i+p) = a i) {q : ℕ} (hq : Nat.Prime q)
    (only : ∀ i ≥ s, ∃ h k : ℕ, primitiveSymbol a i = 2^h * q^k) :
    ∀ t : ℝ, ¬ Test a t := by
  apply no_test_single_odd ha hp per (N := s) (q := q) le_rfl
  intro i hi _ r hr hd
  obtain ⟨h,k,he⟩ := only i hi
  rw [he] at hd
  rcases hr.dvd_mul.mp hd with h₂|h₁
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h₂))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h₁))

theorem no_test_dyadic (ha : Word a) (hp : 0 < p)
    (per : ∀ i ≥ s, a (i+p) = a i)
    (only : ∀ i ≥ s, ∃ h : ℕ, primitiveSymbol a i = 2^h) : ∀ t : ℝ, ¬ Test a t := by
  apply no_test_two_powers ha hp per Nat.prime_two
  intro i hi
  obtain ⟨h,he⟩ := only i hi
  exact ⟨h,0,by simpa using he⟩

/-- The same obstruction applies before removing any common factor. -/
theorem no_test_single_odd_raw (ha : Word a) (hp : 0 < p)
    (per : ∀ i ≥ s, a (i+p) = a i) {q : ℕ}
    (only : ∀ i ≥ s, ∀ r, Nat.Prime r → r ∣ a i → r = 2 ∨ r = q) :
    ∀ t : ℝ, ¬ Test a t := by
  apply no_test_single_odd ha hp per (N := s) (q := q) le_rfl
  intro i hi _ r hr hd
  exact only i hi r hr (hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))

end OddGreedy.PowerTest

namespace OddGreedy.PowerTest.Period

/-- Detect the contribution of an odd valuation on the numerator side. -/
lemma odd_exponent_left {n a : ℕ} (hn : 0 < n) (h : jacobiSym n a = -1) :
    ∃ p, Nat.Prime p ∧ p ∣ n ∧ Odd (n.factorization p) ∧ jacobiSym p a = -1 := by
  let f (p : ℕ) := (p : ℤ) ^ n.factorization p
  have hl : (n.primeFactors.toList.map f).prod = (n : ℤ) := by
    unfold f
    rw [Finset.prod_map_toList]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [← hl,jacobiSym.list_prod_left] at h
  obtain ⟨z,hz,hj⟩ := List.mem_map.mp (List.neg_one_mem_of_prod_eq_neg_one h)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  have hd := Finset.mem_toList.mp hp
  unfold f at hj
  rw [jacobiSym.pow_left] at hj
  have ho : Odd (n.factorization p) := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k,hk⟩
    rw [hk,pow_add] at hj
    have := mul_self_nonneg (jacobiSym (p : ℤ) a ^ k)
    omega
  refine ⟨p,Nat.prime_of_mem_primeFactors hd,Nat.dvd_of_mem_primeFactors hd,ho,?_⟩
  rcases jacobiSym.trichotomy (p : ℤ) a with e|e|e
  · rw [e,zero_pow ho.pos.ne'] at hj
    contradiction
  · rw [e,one_pow] at hj
    contradiction
  · exact e

/-- At a negative phase the neighbour either contributes the factor two
with odd total exponent in 2B, or an odd prime contributes a negative sign. -/
def Neighbour (A B : ℕ) : Prop :=
  (4 ∣ B ∧ Even (B.factorization 2) ∧ (A % 8 = 3 ∨ A % 8 = 5)) ∨
    ∃ p, Nat.Prime p ∧ Odd p ∧ p ∣ B ∧ Odd (B.factorization p) ∧ jacobiSym p A = -1

lemma negative_neighbour {A B : ℕ} (ha : Odd A) (hb : Even B) (hp : 0 < B)
    (hs : sign A B = -1) : Neighbour A B := by
  have he : jacobiSym ((2*B : ℕ) : ℤ) A = -1 := by
    push_cast
    exact hs
  obtain ⟨p,hp',hd,ho,hj⟩ := odd_exponent_left (by positivity : 0 < 2*B) he
  rw [Nat.factorization_mul (by decide) hp.ne',Finsupp.add_apply] at ho
  rcases hp'.eq_two_or_odd with rfl|hod
  · left
    rw [Nat.prime_two.factorization_self,Nat.odd_iff] at ho
    have hf := Nat.prime_two.factorization_pos_of_dvd hp.ne' hb.two_dvd
    refine ⟨(Nat.prime_two.pow_dvd_iff_le_factorization hp.ne' (k := 2)).mpr (by omega),
      Nat.even_iff.mpr (by omega),?_⟩
    rw [Nat.cast_ofNat,jacobiSym.at_two ha,ZMod.χ₈_nat_eq_if_mod_eight] at hj
    have := Nat.odd_iff.mp ha
    split_ifs at hj
    omega
  · right
    have hn : p ≠ 2 := by omega
    have ht : ¬p ∣ 2 := fun h => hn ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp h)
    rw [Nat.factorization_eq_zero_of_not_dvd ht,zero_add] at ho
    exact ⟨p,hp',Nat.odd_iff.mpr hod,(hp'.dvd_mul.mp hd).resolve_left ht,ho,hj⟩

end OddGreedy.PowerTest.Period

namespace OddGreedy.PowerTest
open Period

/-- Once in each of classes 1 and 3 modulo four in every eight steps,
the following even letter obeys the valuation or odd-prime obstruction. -/
theorem test_period_neighbour {a : ℕ → ℕ} {t : ℝ} {s p N c : ℕ}
    (ha : Word a) (ht : Test a t) (hp : 0 < p)
    (per : ∀ i ≥ s, a (i+p) = a i) (hN : s ≤ N) (hc : c = 1 ∨ c = 3) :
    ∃! i, N ≤ i ∧ i < N+8 ∧ Phase (primitiveSymbol a) i c (-1) ∧
      Neighbour (primitiveSymbol a i) (primitiveSymbol a (i+1)) := by
  obtain ⟨i,⟨hl,hr,hs⟩,hu⟩ := test_period_signs ha ht hp per hN hc (Or.inr rfl)
  refine ⟨i,⟨hl,hr,hs,?_⟩,fun j h => hu j ⟨h.1,h.2.1,h.2.2.1⟩⟩
  have hw : Wheel (fun k => primitiveSymbol a (i+k)) :=
    periodic_wheel ha ht hp (s := i) (fun j hj => per j (by omega))
  have ho := hs.1
  have he : (primitiveSymbol a i + primitiveSymbol a (i+1)) % 2 = 1 := hw.alt 0
  exact negative_neighbour (Nat.odd_iff.mpr (by omega)) (Nat.even_iff.mpr (by omega))
    (hw.pos 1) hs.2

end OddGreedy.PowerTest
