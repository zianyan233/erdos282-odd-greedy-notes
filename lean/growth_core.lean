import FormalConjectures.ErdosProblems.«282»

/-!
# Prime-power persistence and a two-prime barrier for rises of size at most three

The input is a tail of reduced step equations, as extracted from the upstream
recursion in forced_word.lean. No boundedness hypothesis on the numerators
or uniform bound on the cancellation factors is used.
-/

namespace OddGreedy.Growth

variable {a b c e d g p q h X Y M : ℕ}

structure Step (a b c e d g : ℕ) : Prop where
  ab : a.Coprime b
  ce : c.Coprime e
  bpos : b ≠ 0
  dpos : d ≠ 0
  gpos : g ≠ 0
  epos : e ≠ 0
  excess : a*d = b + g*c
  denom : b*d = g*e
  parity : (a+c)%2 = 1

/-- A loss of even part of the exponent h needs a cancellation of
at least h+1 copies of p. -/
theorem retain (s : Step a b c e d g) (hp : p.Prime)
    (hpow : p^h ∣ b) (hsmall : g < p^(h+1)) : p^h ∣ e := by
  have hle := (hp.pow_dvd_iff_le_factorization s.bpos).mp hpow
  have hval : g.factorization p ≤ h := by
    by_contra! ht
    exact hsmall.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero s.gpos)
      ((hp.pow_dvd_iff_le_factorization s.gpos).mpr ht))
  have hb := (hp.pow_dvd_iff_le_factorization s.bpos).mpr (hval.trans hle)
  have hd : p^(g.factorization p) ∣ d := by
    apply (Nat.Coprime.of_dvd_left hb s.ab.symm).dvd_of_dvd_mul_left
    rw [s.excess]
    exact dvd_add hb (dvd_mul_of_dvd_left (Nat.ordProj_dvd _ _) _)
  have hd' := (hp.pow_dvd_iff_le_factorization s.dpos).mp hd
  have he := congrArg (fun k : ℕ => k.factorization p) s.denom
  simp only [Nat.factorization_mul s.bpos s.dpos,
    Nat.factorization_mul s.gpos s.epos, Finsupp.add_apply] at he
  exact (hp.pow_dvd_iff_le_factorization s.epos).mpr (by omega)

/-- A short pair of forbidden numerator values. For gap two, the intervening
multiple of three cannot be reached from below the pair by an admissible jump. -/
def Pair (p q M : ℕ) : Prop :=
  ∃ x r : ℕ, 0 < x ∧ x ≤ M ∧ (r = 1 ∨ r = 2) ∧ x % 3 = r ∧
    ((p ∣ x ∧ q ∣ x+r) ∨ (q ∣ x ∧ p ∣ x+r))

lemma flip (h : Pair p q M) : Pair q p M := by
  obtain ⟨x,r,hx,hM,hr,hm,hd⟩ := h
  exact ⟨x,r,hx,hM,hr,hm,hd.symm⟩

lemma short_pair (hx : X%3 = 1) (hy : Y%3 = 1) (he : X+Y+1 = 3*M)
    (hlt : X < Y) (h₁ : p ∣ X) (h₂ : q ∣ X+1) (h₃ : q ∣ Y) (h₄ : p ∣ Y+1) :
    Pair p q M := by
  by_cases hk : X ≤ M
  · exact ⟨X,1,by omega,hk,Or.inl rfl,hx,Or.inl ⟨h₁,h₂⟩⟩
  refine ⟨Y-(X+1),2,by omega,by omega,Or.inr rfl,by omega,Or.inr ⟨Nat.dvd_sub h₃ h₂,?_⟩⟩
  rw [show Y-(X+1)+2 = (Y+1)-X by omega]
  exact Nat.dvd_sub h₄ h₁

theorem crt_pair (hp : p.Prime) (hq : q.Prime) (hp' : 3 < p) (hq' : 3 < q)
    (hne : p ≠ q) : Pair p q (p*q) := by
  have co := (Nat.coprime_primes hp hq).mpr hne
  have co3 : Nat.Coprime 3 (p*q) :=
    Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.coprime_primes (by decide) hp).mpr (by omega),
       (Nat.coprime_primes (by decide) hq).mpr (by omega)⟩
  obtain ⟨u,hu,hv⟩ := Nat.chineseRemainder co 0 (q-1)
  let Z := Nat.chineseRemainder co3 1 u
  let x : ℕ := Z.val
  have hx : x%3 = 1 := Z.property.1
  have hlt : x < 3*(p*q) := Nat.chineseRemainder_lt_mul co3 1 u
    (by decide) (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)
  have h₁ : p ∣ x := Nat.modEq_zero_iff_dvd.mp
    ((Z.property.2.of_dvd (dvd_mul_right p q)).trans hu)
  have h₂ : q ∣ x+1 := by
    have hz := ((Z.property.2.of_dvd (dvd_mul_left q p)).trans hv).add_right 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at hz
    exact Nat.modEq_zero_iff_dvd.mp (hz.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  let y := 3*(p*q)-(x+1)
  have hh : x+y+1 = 3*(p*q) := by unfold y; omega
  have hy : y%3 = 1 := by omega
  have h₃ : q ∣ y := Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) h₂
  have h₄ : p ∣ y+1 := by
    rw [show y+1 = 3*(p*q)-x by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) h₁
  rcases lt_trichotomy x y with h|h|h
  · exact short_pair hx hy hh h h₁ h₂ h₃ h₄
  · rw [← h] at h₄
    exact (hp.not_dvd_one ((Nat.dvd_add_iff_right h₁).mpr h₄)).elim
  · exact flip (short_pair hy hx (by omega) h h₃ h₄ h₁ h₂)

lemma avoid (hp : p.Prime) (hc : c.Coprime e) (he : p ∣ e) (hx : p ∣ X) : c ≠ X := by
  rintro rfl
  have hd := Nat.dvd_gcd hx he
  rw [hc.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

lemma no_jump (s : Step a b c e d g) (hk : c ≤ a+3) (ha : a < X)
    {r : ℕ} (hr : r = 1 ∨ r = 2) (hx : X%3 = r)
    (h₁ : c ≠ X) (h₂ : c ≠ X+r) : c < X := by
  by_contra! ht
  have par := s.parity
  have h3 : 3 ∣ a := by omega
  have h4 : 3 ∣ c := by omega
  have hd : 3 ∣ b := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h4 g)).mpr
    (s.excess ▸ dvd_mul_of_dvd_left h3 d : 3 ∣ b+g*c)
  exact avoid (by decide : Nat.Prime 3) s.ab hd h3 rfl

/-- Given two sufficiently large distinct prime factors of the current
denominator, unboundedness with rises at most three would require a
cancellation of size ≥ p² before the numerator reaches pq. -/
theorem two_prime_trap {u v : ℕ → ℕ}
    (edges : ∀ i, ∃ d g, Step (u i) (v i) (u (i+1)) (v (i+1)) d g ∧
      (u i < p*q → g < p^2))
    (up : ∀ i, u (i+1) ≤ u i + 3)
    (hp : p.Prime) (hq : q.Prime) (hl : 3 < p) (hs : p < q)
    (init : u 0 < p) (hb : p ∣ v 0) (hc : q ∣ v 0) :
    ∀ i, u i < p*q := by
  obtain ⟨x,r,hx,hM,hr,hm,hd⟩ := crt_pair hp hq hl (by omega) hs.ne
  have hstart : u 0 < x := by
    rcases hd with h|h
    · exact init.trans_le (Nat.le_of_dvd hx h.1)
    · exact (init.trans hs).trans_le (Nat.le_of_dvd hx h.1)
  have inv : ∀ i, u i < x ∧ p ∣ v i ∧ q ∣ v i := by
    intro i
    induction i with
    | zero => exact ⟨hstart,hb,hc⟩
    | succ i ih =>
      obtain ⟨d,g,s,hg⟩ := edges i
      have hsmall := hg (ih.1.trans_le hM)
      have hpv : p ∣ v (i+1) := by
        simpa using retain (h := 1) s hp (by simpa using ih.2.1) hsmall
      have hqv : q ∣ v (i+1) := by
        have hsq : g < q^2 := hsmall.trans_le (Nat.pow_le_pow_left hs.le _)
        simpa using retain (h := 1) s hq (by simpa using ih.2.2) hsq
      refine ⟨no_jump s (up i) ih.1 hr hm ?_ ?_,hpv,hqv⟩
      · exact hd.elim (fun h => avoid hp s.ce hpv h.1) (fun h => avoid hq s.ce hqv h.1)
      · exact hd.elim (fun h => avoid hq s.ce hqv h.2) (fun h => avoid hp s.ce hpv h.2)
  exact fun i => (inv i).1.trans_le hM


/-- Exponentially weighted consecutive prime costs in the sorted list. -/
noncomputable def potential (L : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m+1, j => (2^m - 1) * L j + potential L m (j+1)

/-- The difference between growth of the potential and exact doubling
is the slack in the crossing inequality. -/
theorem potential_transfer (L : ℕ → ℝ) (m j : ℕ) :
    potential L m (j+1) - 2 * potential L m j =
    (∑ r ∈ Finset.range m, L (j+r)) - (2^m - 1)*L j := by
  induction m generalizing j with
  | zero => simp [potential]
  | succ m ih =>
    rw [Finset.sum_range_succ', potential, potential, pow_succ]
    have h := ih (j+1)
    simp only [Nat.add_right_comm j 1, ← Nat.add_assoc, Nat.add_zero] at h ⊢
    linarith

theorem potential_bound (L : ℕ → ℝ) (m n : ℕ)
    (cost : ∀ j < n, (2^m - 1)*L j ≤ ∑ r ∈ Finset.range m, L (j+r)) :
    2^n * potential L m 0 ≤ potential L m n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have high := ih (fun j hj => cost j (by omega))
    have step := potential_transfer L m n
    rw [pow_succ]
    linarith [cost n (by omega)]

end OddGreedy.Growth

#check type_of% @Erdos282.erdos_282
#print axioms OddGreedy.Growth.retain
#print axioms OddGreedy.Growth.crt_pair
#print axioms OddGreedy.Growth.two_prime_trap
#print axioms OddGreedy.Growth.potential_bound
