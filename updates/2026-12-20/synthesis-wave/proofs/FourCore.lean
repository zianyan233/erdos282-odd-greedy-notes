import R3Pair
import AuditR2

/-!
# Three odd vertices near a local maximum

With at most four primes in a five-term window, three pairwise coprime
odd numerators would force both intervening even numerators to have
very small odd parts. Their powers of two then agree to enough digits
to contradict the two-step congruences.
-/

open Finset OddAudit
namespace OddGreedy.Four

def ThinAt (a : ℕ → ℕ) (i : ℕ) : Prop :=
  ((a i).primeFactors ∪ (a (i+1)).primeFactors ∪ (a (i+2)).primeFactors ∪
    (a (i+3)).primeFactors ∪ (a (i+4)).primeFactors).card ≤ 4

def Thin (a : ℕ → ℕ) := ∀ i, Odd (a i) → ThinAt a i

variable {x y z E F M : ℕ}

/-- Strip the power of two from a center. The odd part must divide
the opposite odd endpoint. -/
private theorem part (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (ev : Even E)
    (big : 120 < E) (close : E < 2*z) (near : E ≤ z+9) (near' : z ≤ E+9)
    (xy : x.Coprime y) (xz : x.Coprime z) (yz : y.Coprime z)
    (xe : x.Coprime E) (ye : y.Coprime E)
    (thin : (x.primeFactors ∪ E.primeFactors ∪ y.primeFactors ∪ z.primeFactors).card ≤ 4) :
    16 ∣ E := by
  obtain ⟨k,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd (show E ≠ 0 by omega)
  have ud : u ∣ E := by rw [he]; exact dvd_mul_left _ _
  have uu : 0 < u := hu.pos
  have uk : 0 < k := by
    by_contra! neg
    rw [show k = 0 by omega,pow_zero,one_mul] at he
    exact (Nat.not_even_iff_odd.mpr hu) (he ▸ ev)
  have hu' : 2*u ≤ E := by
    rw [he]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow uk.ne' _)
  have c2x := Nat.coprime_two_left.mpr ox
  have c2y := Nat.coprime_two_left.mpr oy
  have c2z := Nat.coprime_two_left.mpr oz
  have cx := xz.mul_right (xe.of_dvd_right ud)
  have cy := yz.mul_right (ye.of_dvd_right ud)
  have cc : (2*(x*y)).Coprime (z*u) :=
    (c2z.mul_right (Nat.coprime_two_left.mpr hu)).mul_left (cx.mul_left cy)
  have sub : (2*(x*y)*(z*u)).primeFactors ⊆
      x.primeFactors ∪ E.primeFactors ∪ y.primeFactors ∪ z.primeFactors := by
    rw [cc.primeFactors_mul,(c2x.mul_right c2y).primeFactors_mul,xy.primeFactors_mul,
      Nat.primeFactors_mul (by omega : z ≠ 0) uu.ne']
    have sub₂ := Nat.primeFactors_mono ev.two_dvd (by omega : E ≠ 0)
    have subu := Nat.primeFactors_mono ud (by omega : E ≠ 0)
    grind
  have hc := (card_le_card sub).trans thin
  rw [cc.primeFactors_mul,card_union_of_disjoint cc.disjoint_primeFactors,
      (c2x.mul_right c2y).primeFactors_mul,
      card_union_of_disjoint (c2x.mul_right c2y).disjoint_primeFactors,
      xy.primeFactors_mul,card_union_of_disjoint xy.disjoint_primeFactors] at hc
  have h₁ := card_pos.mpr (Nat.nonempty_primeFactors.mpr hx)
  have h₂ := card_pos.mpr (Nat.nonempty_primeFactors.mpr hy)
  have h₃ := card_pos.mpr (Nat.nonempty_primeFactors.mpr (by decide : 1 < 2))
  have h₄ := card_pos.mpr (Nat.nonempty_primeFactors.mpr (by nlinarith : 1 < z*u))
  obtain ⟨p,j,hp,_,hj⟩ := (isPrimePow_nat_iff _).mp
    (isPrimePow_iff_card_primeFactors_eq_one.mpr (show (z*u).primeFactors.card = 1 by omega))
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow hp).mp
    (show u ∣ p^j by rw [hj]; exact dvd_mul_left _ _)
  obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow hp).mp
    (show z ∣ p^j by rw [hj]; exact dvd_mul_right _ _)
  have uz : u ∣ z := by
    have hrs : r ≤ s := by
      by_contra! hh
      have hle := Nat.pow_le_pow_right hp.pos hh.le
      omega
    rw [hr,hs]
    exact pow_dvd_pow _ hrs
  have small : u ≤ 9 := by
    have hne : E ≠ z := fun e => Nat.not_even_iff_odd.mpr oz (e ▸ ev)
    rcases lt_or_gt_of_ne hne with hh|hh
    · exact (Nat.le_of_dvd (by omega : 0 < z-E) (Nat.dvd_sub uz ud)).trans (by omega)
    · exact (Nat.le_of_dvd (by omega : 0 < E-z) (Nat.dvd_sub ud uz)).trans (by omega)
  have hk : 4 ≤ k := by
    by_contra! hh
    have ht := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show k ≤ 3 by omega)) small
    norm_num at ht
    omega
  rw [he]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hk) _

theorem apart (ox : Odd x) (small : (x ≤ z+8 ∧ z ≤ x+8) ∨ ¬3 ∣ x)
    (dist : x+2 = z ∨ z+2 = x ∨ x+4 = z ∨ z+4 = x ∨ x+6 = z ∨
      x+8 = z ∨ x+12 = z) (six : x+6 = z → ¬3 ∣ x) : x.Coprime z := by
  apply Nat.coprime_of_dvd
  intro p hp hx hz
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr ox (even_iff_two_dvd.mpr hx)
  have away (n : ℕ) (he : x+n=z ∨ z+n=x) : p ∣ n := by
    rcases he with h|h
    · exact (Nat.dvd_add_iff_right hx).mpr (h.symm ▸ hz)
    · exact (Nat.dvd_add_iff_right hz).mpr (h.symm ▸ hx)
  have aux (n : ℕ) (hd : p ∣ 2^n) : False :=
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
  have three (hd : p ∣ 3) (ht : ¬ 3 ∣ x) : False := by
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
    exact ht (he ▸ hx)
  rcases dist with h|h|h|h|h|h|h
  · exact aux 1 (away 2 (.inl h))
  · exact aux 1 (away 2 (.inr h))
  · exact aux 2 (away 4 (.inl h))
  · exact aux 2 (away 4 (.inr h))
  · have hd : p ∣ 2*3 := away 6 (.inl h)
    exact three ((hp.dvd_mul.mp hd).resolve_left (aux 1)) (six h)
  · exact aux 3 (away 8 (.inl h))
  · have hd : p ∣ 4*3 := away 12 (.inl h)
    exact three ((hp.dvd_mul.mp hd).resolve_left (aux 2)) (small.resolve_left (by omega))

private theorem symm_sum (ey : Even E)
    (h : ∃ d : ℕ, Odd d ∧ 2*E ∣ x*d^2+y) :
    (x+y)%4=0 ∧ (4 ∣ E → (x+y)%8=0) := by
  obtain ⟨d,hd,he⟩ := h
  have hsq : d^2%8 = 1 := by
    have := Nat.odd_iff.mp hd
    rw [Nat.pow_mod]
    rcases (show d%8=1 ∨ d%8=3 ∨ d%8=5 ∨ d%8=7 by omega) with t|t|t|t <;> rw [t]
  constructor
  · have h4 : 4 ∣ 2*E := Nat.mul_dvd_mul (dvd_refl _) ey.two_dvd
    have ht := Nat.mod_eq_zero_of_dvd (h4.trans he)
    rw [Nat.add_mod,Nat.mul_mod,show d^2%4=1 by omega,mul_one,Nat.mod_mod] at ht
    rwa [Nat.add_mod]
  · intro h4
    have h8 : 8 ∣ 2*E := Nat.mul_dvd_mul (dvd_refl _) h4
    have ht := Nat.mod_eq_zero_of_dvd (h8.trans he)
    rw [Nat.add_mod,Nat.mul_mod,hsq,mul_one,Nat.mod_mod] at ht
    rwa [Nat.add_mod]

set_option maxHeartbeats 900000 in
private theorem reflect_arithmetic
    (M : ℕ) (large : 130 < M)
    (hx : x ≤ M) (hy : y ≤ M) (hz : z ≤ M)
    (mx : y = M ∨ z = M) (ly : M ≤ y+6) (lz : M ≤ z+6)
    (u : E ≤ x+3) (v : y ≤ E+3) (w : F ≤ y+3) (t : z ≤ F+3)
    (ox : Odd x) (oy : Odd y) (oz : Odd z) (ee : Even E) (ef : Even F)
    (xe : x.Coprime E) (ye : y.Coprime E) (yf : y.Coprime F) (zf : z.Coprime F)
    (yz : y.Coprime z) (c₁ : (x+y)%4=0 ∧ (4 ∣ E → (x+y)%8=0))
    (c₂ : (y+z)%4=0 ∧ (4 ∣ F → (y+z)%8=0))
    (thin : (x.primeFactors ∪ E.primeFactors ∪ y.primeFactors ∪
      F.primeFactors ∪ z.primeFactors).card ≤ 4) : x = z := by
  by_contra diff
  have odd := Nat.odd_iff.mp oy
  have xx : 1 < x := by omega
  have yy : 1 < y := by omega
  have zz : 1 < z := by omega
  have f₃ (hh : x+6 ≤ y) : ¬ 3 ∣ x := fun hd =>
    Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) hd (by omega : 3 ∣ E) xe
  have xy : x.Coprime y :=
    apart ox (.inl (by omega)) (by omega) (fun hh => f₃ hh.le)
  have xz : x.Coprime z := by
    apply apart ox
    · by_cases h : x+8 < z
      · right
        apply f₃
        omega
      · left; omega
    · omega
    · intro h; omega
  have hE : 16 ∣ E :=
    part xx yy zz ox oy oz ee (by omega) (by omega) (by omega) (by omega)
      xy xz yz xe ye ((card_le_card (by grind)).trans thin)
  have hF : 16 ∣ F :=
    part zz yy xx oz oy ox ef (by omega) (by omega) (by omega) (by omega)
      yz.symm xz.symm xy.symm zf yf ((card_le_card (by grind)).trans thin)
  have h₁ := c₁.2 (by omega)
  have h₂ := c₂.2 (by omega)
  omega

variable {a b d g : ℕ → ℕ}

theorem parity (h : Trace a b d g) (i : ℕ) : (a i+a (i+1))%2=1 := by
  have he := congrArg (fun z => z%2) (h.step i).eq
  simp only [Nat.mul_mod,Nat.add_mod,Nat.mod_mod,Nat.odd_iff.mp (h.step i).on',
    Nat.odd_iff.mp (h.step i).odd.1,Nat.odd_iff.mp (h.step i).ob,one_mul,mul_one] at he
  omega

/-- Identify the preceding odd vertex by reflecting across the middle one. -/
theorem reflect (h : Trace a b d g) (i M : ℕ)
    (up : ∀ j, i ≤ j → j < i+4 → a (j+1) ≤ a j +3)
    (thin : ThinAt a i) (large : 130 < M)
    (hx : a i ≤ M) (hy : a (i+2) ≤ M) (hz : a (i+4) ≤ M)
    (mx : a (i+2) = M ∨ a (i+4) = M) (ly : M ≤ a (i+2)+6) (lz : M ≤ a (i+4)+6)
    (oy : Odd (a (i+2))) (yz : (a (i+2)).Coprime (a (i+4))) :
    a i = a (i+4) := by
  have u := up i (by omega) (by omega)
  have v := up (i+1) (by omega) (by omega)
  have w := up (i+2) (by omega) (by omega)
  have t := up (i+3) (by omega) (by omega)
  have p₁ := parity h i
  have p₂ := parity h (i+1)
  have p₃ := parity h (i+2)
  have p₄ := parity h (i+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at p₂ p₃ p₄ v w t
  have := Nat.odd_iff.mp oy
  have ee : Even (a (i+1)) := Nat.even_iff.mpr (by omega)
  have ef : Even (a (i+3)) := Nat.even_iff.mpr (by omega)
  have s₁ := R3.pair_of_steps (h.step i) (h.step (i+1))
  have s₂ := R3.pair_of_steps (h.step (i+2)) (h.step (i+3))
  simp only [Nat.add_assoc, Nat.reduceAdd] at s₁ s₂
  exact reflect_arithmetic M large hx hy hz mx ly lz u v w t
    (Nat.odd_iff.mpr (by omega)) oy (Nat.odd_iff.mpr (by omega)) ee ef
    s₁.left s₁.right.symm s₂.left s₂.right.symm yz
    (symm_sum ee (s₁.pure (by omega) (by omega)))
    (symm_sum ef (s₂.pure (by omega) (by omega))) thin

#print axioms reflect
end OddGreedy.Four
