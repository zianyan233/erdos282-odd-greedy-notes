import Period

/-!
# Signs and prime divisors on an eight-step interval

The reciprocity argument in `Period` transports the sign at an odd
letter. Each pair consisting of a residue modulo four and a sign occurs
exactly once. The character at the negative phase in class one detects
an odd exponent outside any prescribed prime in class three.
-/

namespace OddGreedy.PowerTest.Period

/-- A prime detected by a negative character can be taken with odd exponent. -/
theorem odd_exponent {x : ℤ} {n : ℕ} (hn : 0 < n) (h : jacobiSym x n = -1) :
    ∃ p, Nat.Prime p ∧ p ∣ n ∧ Odd (n.factorization p) ∧ jacobiSym x p = -1 := by
  let l := n.primeFactors.toList.map (fun p => p ^ n.factorization p)
  have hl : l.prod = n := by
    unfold l
    rw [Finset.prod_map_toList,← Nat.prod_primeFactors_pow_factorization hn.ne']
  have hz : ∀ z ∈ l, z ≠ 0 := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp)).ne_zero
  rw [← hl,jacobiSym.list_prod_right hz] at h
  obtain ⟨z,hz',hj⟩ := List.mem_map.mp (List.neg_one_mem_of_prod_eq_neg_one h)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz'
  have hd := Finset.mem_toList.mp hp
  rw [jacobiSym.pow_right] at hj
  have ho : Odd (n.factorization p) := by
    apply Nat.not_even_iff_odd.mp
    rintro ⟨k,hk⟩
    rw [hk,pow_add] at hj
    have := mul_self_nonneg (jacobiSym x p ^ k)
    omega
  refine ⟨p,Nat.prime_of_mem_primeFactors hd,Nat.dvd_of_mem_primeFactors hd,ho,?_⟩
  rcases jacobiSym.trichotomy x p with e|e|e
  · rw [e,zero_pow ho.pos.ne'] at hj
    contradiction
  · rw [e,one_pow] at hj
    contradiction
  · exact e

lemma prime_three {n : ℕ} (h : n % 4 = 3) :
    ∃ q, Nat.Prime q ∧ q % 4 = 3 ∧ q ∣ n ∧ Odd (n.factorization q) := by
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  have hj : jacobiSym (-1) n = -1 := by
    rw [jacobiSym.at_neg_one ho,ZMod.χ₄_nat_three_mod_four h]
  obtain ⟨q,hq,hd,he,hs⟩ := odd_exponent ho.pos hj
  refine ⟨q,hq,?_,hd,he⟩
  have hqo := ho.of_dvd_nat hd
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hqo) with hc|hc
  · rw [jacobiSym.at_neg_one hqo,ZMod.χ₄_nat_one_mod_four hc] at hs
    contradiction
  · exact hc

lemma prime_outside {n b q : ℕ} (h : n % 4 = 1) (hs : sign n b = -1)
    (hq : q % 4 = 3) :
    ∃ r, Nat.Prime r ∧ r ≠ q ∧ r ∣ n ∧ Odd (n.factorization r) ∧
      (sign r b = -1 ∨ jacobiSym (-(2 * (b : ℤ))) r = -1) := by
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  obtain ⟨r,hr,hd,he,hj⟩ := odd_exponent ho.pos hs
  by_cases eq : r = q
  · subst r
    have hqo := ho.of_dvd_nat hd
    have hn : jacobiSym (-(2 * (b : ℤ))) n = -1 := by
      rw [jacobiSym.neg _ ho,ZMod.χ₄_nat_one_mod_four h,one_mul]
      exact hs
    obtain ⟨p,hp,hd',he',hj'⟩ := odd_exponent ho.pos hn
    refine ⟨p,hp,?_,hd',he',Or.inr hj'⟩
    rintro rfl
    rw [jacobiSym.neg _ hqo,ZMod.χ₄_nat_three_mod_four hq,hj] at hj'
    norm_num at hj'
  exact ⟨r,hr,eq,hd,he,Or.inl hj⟩

/-- The two characters are indexed by the odd letter and its right neighbour. -/
def Phase (u : ℕ → ℕ) (i c : ℕ) (e : ℤ) : Prop :=
  u i % 4 = c ∧ sign (u i) (u (i+1)) = e

namespace Wheel

variable {u : ℕ → ℕ} {c : ℕ} {e : ℤ}

lemma odd_start (h : Wheel u) (N : ℕ) :
    ∃ i, N ≤ i ∧ i < N+2 ∧ Odd (u i) := by
  have ht := h.alt N
  by_cases ho : Odd (u N)
  · exact ⟨N,by omega,by omega,ho⟩
  rw [Nat.odd_iff] at ho
  exact ⟨N+1,by omega,by omega,Nat.odd_iff.mpr (by omega)⟩

lemma phase_exists (h : Wheel u) (N : ℕ) (hc : c = 1 ∨ c = 3) (he : e = 1 ∨ e = -1) :
    ∃ i, N ≤ i ∧ i < N+8 ∧ Phase u i c e := by
  obtain ⟨j,hj,hj',ho⟩ := h.odd_start N
  obtain ⟨k,hk,hk',hok,hm⟩ : ∃ k, N ≤ k ∧ k < N+4 ∧ Odd (u k) ∧ u k % 4 = c := by
    by_cases hm : u j % 4 = c
    · exact ⟨j,hj,by omega,ho,hm⟩
    obtain ⟨ho',h4,_⟩ := h.hop j ho
    have := Nat.odd_iff.mp ho
    exact ⟨j+2,by omega,by omega,ho',by omega⟩
  by_cases eq : sign (u k) (u (k+1)) = e
  · exact ⟨k,hk,by omega,hm,eq⟩
  obtain ⟨_,h4,hf⟩ := h.flip k hok
  have hs := sign_sq hok (h.cop k)
  have hz : sign (u k) (u (k+1)) ≠ 0 := by intro z; simp [z] at hs
  have ht : sign (u k) (u (k+1)) = 1 ∨ sign (u k) (u (k+1)) = -1 :=
    (jacobiSym.trichotomy _ _).resolve_left hz
  change sign (u k) (u (k+1)) = -sign (u (k+4)) (u (k+4+1)) at hf
  exact ⟨k+4,by omega,by omega,h4.trans hm,by omega⟩

lemma apart (h : Wheel u) {i j : ℕ} (hi : i < j) (hj : j < i+8)
    (ho : Odd (u i)) (hc : u j % 4 = u i % 4) :
    sign (u j) (u (j+1)) = -sign (u i) (u (i+1)) := by
  obtain ⟨ho₂,h₂,_⟩ := h.hop i ho
  obtain ⟨ho₄,h₄,hf⟩ := h.flip i ho
  obtain ⟨ho₆,h₆,_⟩ := h.hop (i+4) ho₄
  have hi' := Nat.odd_iff.mp ho
  have h₁ := h.alt i
  change (u (i+4) + u (i+6)) % 4 = 0 at h₆
  have h₃ : (u (i+2) + u (i+3)) % 2 = 1 := h.alt (i+2)
  have h₅ : (u (i+4) + u (i+5)) % 2 = 1 := h.alt (i+4)
  have h₇ : (u (i+6) + u (i+7)) % 2 = 1 := h.alt (i+6)
  have he : j = i+4 := by
    rcases (show j = i+1 ∨ j = i+2 ∨ j = i+3 ∨ j = i+4 ∨ j = i+5 ∨ j = i+6 ∨ j = i+7
      by omega) with h|h|h|h|h|h|h <;> subst j <;> omega
  rw [he,hf,neg_neg]

theorem exact_phase (h : Wheel u) (N : ℕ) (hc : c = 1 ∨ c = 3) (he : e = 1 ∨ e = -1) :
    ∃! i, N ≤ i ∧ i < N+8 ∧ Phase u i c e := by
  obtain ⟨i,hl,hr,hi,hsi⟩ := h.phase_exists N hc he
  refine ⟨i,⟨hl,hr,hi,hsi⟩,?_⟩
  rintro j ⟨jl,jr,hj,hsj⟩
  rcases lt_trichotomy j i with lt|eq|gt
  · have := h.apart lt (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
    omega
  · exact eq
  · have := h.apart gt (by omega) (Nat.odd_iff.mpr (by omega)) (by omega)
    omega

/-- Both primes already occur in odd letters, and both occur to odd exponents. -/
theorem support (h : Wheel u) (N : ℕ) :
    ∃ i j q r, N ≤ i ∧ i < N+8 ∧ N ≤ j ∧ j < N+8 ∧
      Phase u i 3 (-1) ∧ Phase u j 1 (-1) ∧
      Nat.Prime q ∧ q % 4 = 3 ∧ q ∣ u i ∧ Odd ((u i).factorization q) ∧
      Nat.Prime r ∧ r ≠ q ∧ r ∣ u j ∧ Odd ((u j).factorization r) ∧
      (sign r (u (j+1)) = -1 ∨ jacobiSym (-(2 * (u (j+1) : ℤ))) r = -1) := by
  obtain ⟨i,hl,hr,hi⟩ := h.phase_exists N (Or.inr rfl : 3 = 1 ∨ 3 = 3) (Or.inr rfl)
  obtain ⟨j,jl,jr,hj⟩ := h.phase_exists N (Or.inl rfl : 1 = 1 ∨ 1 = 3) (Or.inr rfl)
  obtain ⟨q,hq,hq',hd,he⟩ := prime_three hi.1
  exact ⟨i,j,q, (prime_outside hj.1 hj.2 hq').choose,hl,hr,jl,jr,hi,hj,hq,hq',hd,he,
    (prime_outside hj.1 hj.2 hq').choose_spec⟩

end Wheel
end OddGreedy.PowerTest.Period
