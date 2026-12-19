import R3Pair

/-!
# A local criterion for termination using three consecutive numerators

The prime set can change at every step. Each edge may meet either a rise
cap of three or a growth factor below the square root of two.
-/

open Filter Erdos282 OddGreedy.Forced
namespace OddGreedy.R3

def Rise (a c : ℕ) : Prop := c ≤ a + 3 ∨ c^2 < 2*a^2

def Dyadic (c : ℕ) : Prop := ∃ k : ℕ, c = 2^k

def Sparse (a c e : ℕ) : Prop :=
  Even c → ¬ Dyadic c → a ≤ 2*e → (a*c*e).primeFactors.card ≤ 3

private theorem dyadic_of_even {c : ℕ} (hc : Even c) (h : IsPrimePow c) :
    Dyadic c := by
  obtain ⟨p,k,hp,_,he⟩ := (isPrimePow_nat_iff _).mp h
  have dp : 2 ∣ p^k := by rw [he]; exact even_iff_two_dvd.mp hc
  have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow dp)
  exact ⟨k,by rw [hp2,he]⟩

private theorem flanks {a c e : ℕ} (H : Pair a c e) (ha : 2 ≤ a) (hc : 2 ≤ c)
    (he : 2 ≤ e) (ev : Even c) (nd : ¬ Dyadic c)
    (h : (a*c*e).primeFactors.card ≤ 3) :
    ∃ p r s : ℕ, 2 ≤ p ∧ a = p^r ∧ e = p^s := by
  have hpc : ¬ IsPrimePow c := fun hh => nd (dyadic_of_even ev hh)
  have h2 : 1 < c.primeFactors.card := Finset.one_lt_card_iff_nontrivial.mpr
    ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hc).mp hpc)
  have hcop := Nat.coprime_mul_iff_right.mpr ⟨H.left.symm,H.right⟩
  rw [show a*c*e = c*(a*e) by ring,hcop.primeFactors_mul,
      Finset.card_union_of_disjoint hcop.disjoint_primeFactors] at h
  have hpos : 0 < (a*e).primeFactors.card := Finset.card_pos.mpr
    (Nat.nonempty_primeFactors.mpr (by nlinarith))
  have hpp := isPrimePow_iff_card_primeFactors_eq_one.mpr
    (show (a*e).primeFactors.card = 1 by omega)
  obtain ⟨p,k,hp,_,hk⟩ := (isPrimePow_nat_iff _).mp hpp
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow hp).mp
    (show a ∣ p^k by rw [hk]; exact dvd_mul_right _ _)
  obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow hp).mp
    (show e ∣ p^k by rw [hk]; exact dvd_mul_left _ _)
  exact ⟨p,r,s,hp.two_le,hr,hs⟩


private theorem double_gap {p a c : ℕ} (hp : 2 ≤ p)
    (ha : ∃ i : ℕ, a = p^i) (hc : ∃ j : ℕ, c = p^j) (hlt : a < c) : 2*a ≤ c := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hc
  have hij : i < j := by
    by_contra! hn
    exact not_le_of_gt hlt (Nat.pow_le_pow_right (by omega) hn)
  calc
    _ ≤ p*p^i := Nat.mul_le_mul_right _ hp
    _ = p^(i+1) := (pow_succ' p i).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hij

private theorem separates {a c e : ℕ} (H : Pair a c e) (ha : 2 ≤ a) (hc : 2 ≤ c)
    (he : 2 ≤ e) (ev : Even c) (nd : ¬ Dyadic c) (hs : Sparse a c e)
    (h : a ≤ 2*e) (h' : e ≤ 2*a) (oa : Odd a) (oe : Odd e) : a = e := by
  obtain ⟨p,r,s,hp,hr,ht⟩ := flanks H ha hc he ev nd (hs ev nd h)
  have fa := Nat.odd_iff.mp oa
  have fe := Nat.odd_iff.mp oe
  rcases lt_trichotomy a e with l|l|l
  · have := double_gap hp ⟨r,hr⟩ ⟨s,ht⟩ l
    omega
  · exact l
  · have := double_gap hp ⟨s,ht⟩ ⟨r,hr⟩ l
    omega

private theorem quad {a c : ℕ} (h : Rise a c) (ha : 8 ≤ a) : c^2 < 2*a^2 := by
  rcases h with h|h
  · nlinarith [Nat.pow_le_pow_left h 2]
  · exact h

private theorem tight {a c : ℕ} (h : c^2 < 2*a^2) : 2*c ≤ 3*a := by
  by_contra! hn
  nlinarith [Nat.pow_le_pow_left (show 3*a ≤ 2*c by omega) 2]

private theorem small {a c : ℕ} (h : Rise a c) (ha : a ≤ 11) : c ≤ 15 := by
  rcases h with h|h
  · omega
  · nlinarith [Nat.pow_le_pow_left ha 2]

private theorem dyadic_le_eight {c : ℕ} (h : Dyadic c) (hc : c ≤ 15) : c ≤ 8 := by
  by_contra! hn
  have := double_gap (by decide : 2 ≤ 2) (show Dyadic 8 from ⟨3,rfl⟩) h hn
  omega

private theorem small_next {a c e : ℕ} (H : Pair a c e)
    (ha : 2 ≤ a) (hc : 2 ≤ c) (he : 2 ≤ e) (oa : Odd a) (ev : Even c) (oe : Odd e)
    (r : Rise a c) (s : Rise c e) (hs : Sparse a c e) (h : a ≤ 11) : e ≤ 11 := by
  have hl := small r h
  by_contra! hn
  have ec : 8 < c := by
    by_contra! hl'
    rcases s with s|s
    · omega
    · nlinarith [Nat.pow_le_pow_left hl' 2]
  have nd : ¬ Dyadic c := fun dt => ec.not_ge (dyadic_le_eight dt hl)
  have ha' := Nat.odd_iff.mp oa
  have he' := Nat.odd_iff.mp oe
  have hex : e ≤ 2*a := by
    by_cases h8 : 8 ≤ a
    · have r' := quad r h8
      have s' := quad s (by omega)
      nlinarith
    · rcases r with r|r
      · rcases s with s|s
        · omega
        · nlinarith [Nat.pow_le_pow_left r 2]
      · nlinarith [quad (a := c) (c := e) s (by omega)]
  have := separates H ha hc he ev nd hs (by omega) hex oa oe
  omega


/-- Above the small range, an odd pair of comparable size can only
straddle a power of two. -/
private theorem center {a c e : ℕ} (H : Pair a c e)
    (ha : 11 < a) (hc : 2 ≤ c) (he : 11 < e)
    (oa : Odd a) (ev : Even c) (oe : Odd e)
    (r : Rise a c) (s : Rise c e) (hs : Sparse a c e) (h : a ≤ 2*e) :
    Dyadic c ∧ c^2 < 2*a^2 ∧ e^2 < 2*c^2 := by
  have hl : 8 ≤ c := by
    by_contra! hn
    rcases s with s|s
    · omega
    · nlinarith
  have hr := quad r (by omega)
  have ht := quad s hl
  refine ⟨?_,hr,ht⟩
  by_contra nd
  have eq := separates H (by omega) hc (by omega) ev nd hs h (by nlinarith) oa oe
  subst e
  have := H.even_middle (by omega) hc (by omega) ev (tight ht) (tight hr)
  have ho := Nat.odd_iff.mp oa
  omega

private theorem lock_center {p c a e m : ℕ}
    (dp : Dyadic p) (dc : Dyadic c)
    (hp : p^2 < 2*m^2) (ha : a^2 < 2*p^2)
    (hc : c^2 < 2*a^2) (he : e^2 < 2*c^2) (hm : m ≤ e) :
    c = p := by
  rcases lt_trichotomy c p with l|l|l
  · have := double_gap (by decide : 2 ≤ 2) dc dp l
    nlinarith [Nat.pow_le_pow_left this 2, Nat.pow_le_pow_left hm 2]
  · exact l
  · have := double_gap (by decide : 2 ≤ 2) dp dc l
    nlinarith [Nat.pow_le_pow_left this 2]

variable {x : ℚ} {N : ℕ}

private structure Orbit (x : ℚ) (N : ℕ) : Prop where
  low : ∀ i ≥ N, 2 ≤ U x i
  parity : ∀ i ≥ N, (U x i + U x (i+1)) % 2 = 1
  pair : ∀ i ≥ N, Pair (U x i) (U x (i+1)) (U x (i+2))
  rise : ∀ i ≥ N, Rise (U x i) (U x (i+1))
  thin : ∀ i ≥ N, Sparse (U x i) (U x (i+1)) (U x (i+2))

private theorem Orbit.afterOdd (H : Orbit x N) {i : ℕ} (hi : N ≤ i)
    (ho : Odd (U x i)) : Even (U x (i+1)) := by
  have hp := H.parity i hi
  have := Nat.odd_iff.mp ho
  exact Nat.even_iff.mpr (by omega)

private theorem Orbit.afterEven (H : Orbit x N) {i : ℕ} (hi : N ≤ i)
    (ho : Even (U x i)) : Odd (U x (i+1)) := by
  have hp := H.parity i hi
  have := Nat.even_iff.mp ho
  exact Nat.odd_iff.mpr (by omega)


/-- A large odd numerator must decrease at least once below its
starting value in the next three odd positions. -/
private theorem Orbit.below (H : Orbit x N) {i : ℕ} (hi : N ≤ i)
    (o0 : Odd (U x i)) (hm : 11 < U x i)
    (m2 : U x i ≤ U x (i+2)) (m4 : U x i ≤ U x (i+4))
    (m6 : U x i ≤ U x (i+6)) : False := by
  have e1 := H.afterOdd hi o0
  have o2 := H.afterEven (by omega) e1
  have e3 := H.afterOdd (by omega) o2
  have o4 := H.afterEven (by omega) e3
  have e5 := H.afterOdd (by omega) o4
  have o6 := H.afterEven (by omega) e5
  have l1 := H.low (i+1) (by omega)
  have l2 := H.low (i+2) (by omega)
  have l3 := H.low (i+3) (by omega)
  have l4 := H.low (i+4) (by omega)
  have l5 := H.low (i+5) (by omega)
  obtain ⟨dp,p0,p2⟩ := center (H.pair i hi) hm l1 (hm.trans_le m2) o0 e1 o2
    (H.rise i hi) (H.rise (i+1) (by omega)) (H.thin i hi) (by omega)
  have b2 : U x (i+2) ≤ 2*U x i := by nlinarith only [p0,p2]
  obtain ⟨dq,q2,q4⟩ := center (H.pair (i+2) (by omega)) (hm.trans_le m2)
    l3 (hm.trans_le m4) o2 e3 o4 (H.rise _ (by omega)) (H.rise _ (by omega))
    (H.thin _ (by omega)) (le_trans b2 (Nat.mul_le_mul_left 2 m4))
  have eq3 := lock_center dp dq p0 p2 q2 q4 m4
  change U x (i+4)^2 < 2*U x (i+3)^2 at q4
  rw [eq3] at q4
  have b4 : U x (i+4) ≤ 2*U x i := by nlinarith only [p0,q4]
  obtain ⟨dr,r4,r6⟩ := center (H.pair (i+4) (by omega)) (hm.trans_le m4)
    l5 (hm.trans_le m6) o4 e5 o6 (H.rise _ (by omega)) (H.rise _ (by omega))
    (H.thin _ (by omega)) (le_trans b4 (Nat.mul_le_mul_left 2 m6))
  have eq5 := lock_center dp dr p0 q4 r4 r6 m6
  have t1 : Pair (U x (i+1)) (U x (i+2)) (U x (i+3)) := H.pair _ (by omega)
  have t2 : Pair (U x (i+2)) (U x (i+3)) (U x (i+4)) := H.pair _ (by omega)
  have t3 : Pair (U x (i+3)) (U x (i+4)) (U x (i+5)) := H.pair _ (by omega)
  change U x (i+3)^2 < 2*U x (i+2)^2 at q2
  change U x (i+5)^2 < 2*U x (i+4)^2 at r4
  rw [eq3] at t1 t2 t3 e3 q2
  rw [eq5] at t3 r4
  have h2 := t1.equal_even l1 l2 o2 (tight q2) (tight p2)
  have h4 := t3.equal_even l1 l4 o4 (tight r4) (tight q4)
  have h24 := t2.even_middle l2 l1 l4 e3 (tight p2) (tight r4)
  omega


private theorem Orbit.small_odd (H : Orbit x N) :
    ∃ i ≥ N, Odd (U x i) ∧ U x i ≤ 11 := by
  classical
  have hex : ∃ m, ∃ i ≥ N, Odd (U x i) ∧ U x i = m := by
    rcases Nat.even_or_odd (U x N) with h|h
    · exact ⟨_,N+1,by omega,H.afterEven le_rfl h,rfl⟩
    · exact ⟨_,N,le_rfl,h,rfl⟩
  obtain ⟨i,hi,ho,hm⟩ := Nat.find_spec hex
  have mn (j : ℕ) (hj : N ≤ j) (oj : Odd (U x j)) : U x i ≤ U x j := by
    rw [hm]
    exact Nat.find_min' hex ⟨j,hj,oj,rfl⟩
  have o2 := H.afterEven (by omega) (H.afterOdd hi ho)
  have o4 := H.afterEven (by omega) (H.afterOdd (by omega) o2)
  have o6 := H.afterEven (by omega) (H.afterOdd (by omega) o4)
  refine ⟨i,hi,ho,?_⟩
  by_contra! hn
  exact H.below hi ho hn (mn _ (by omega) o2) (mn _ (by omega) o4) (mn _ (by omega) o6)

private theorem Orbit.small_tail (H : Orbit x N) : ∃ i, ∀ j ≥ i, U x j ≤ 15 := by
  obtain ⟨i,hi,ho,hm⟩ := H.small_odd
  have loop (k : ℕ) : Odd (U x (i+2*k)) ∧ U x (i+2*k) ≤ 11 := by
    induction k with
    | zero => exact ⟨ho,hm⟩
    | succ k ih =>
      let t := i+2*k
      rw [show i+2*(k+1) = t+2 by unfold t; omega]
      have ht : N ≤ t := by unfold t; omega
      have ev := H.afterOdd ht ih.1
      have oe := H.afterEven (by omega) ev
      exact ⟨oe,small_next (H.pair t ht) (H.low _ ht)
        (H.low (t+1) (by omega)) (H.low (t+2) (by omega)) ih.1 ev oe
        (H.rise _ ht) (H.rise (t+1) (by omega)) (H.thin _ ht) ih.2⟩
  refine ⟨i,fun j hj => ?_⟩
  let k := (j-i)/2
  have hk := (loop k).2
  have hc := small (H.rise (i+2*k) (by omega)) hk
  rcases (show j = i+2*k ∨ j = i+2*k+1 by unfold k; omega) with h|h <;>
    rw [h] <;> omega


/-- The local support restriction is required only at even centers
which are not powers of two and only when the flanking odd numerators
do not drop by a factor greater than two. -/
theorem terminate_of_windows (hx : x ∈ Set.Ioo 0 1) (hd : Odd x.den)
    (hr : ∀ i ≥ N, Rise (U x i) (U x (i+1)))
    (hs : ∀ i ≥ N, Sparse (U x i) (U x (i+1)) (U x (i+2))) :
    greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0 := by
  by_contra h
  let T := max 6 N
  have steps (i : ℕ) (hi : i ≥ T) : ∃ d g, Step (U x i) (V x i) (U x (i+1)) (V x (i+1)) d g :=
    (tail_info (ready_inf hx hd h (show 6 ≤ i by unfold T at hi; omega))).2.2
  have hh : Orbit x T := by
    refine ⟨fun i hi => two_inf hx hd h (by unfold T at hi; omega),?_,?_,
      fun i hi => hr _ ((le_max_right 6 N).trans hi),
      fun i hi => hs _ ((le_max_right 6 N).trans hi)⟩
    · intro i hi
      obtain ⟨d,g,s⟩ := steps i hi
      have he := congrArg (fun z => z%2) s.eq
      simp only [Nat.mul_mod,Nat.add_mod,Nat.mod_mod,Nat.odd_iff.mp s.on',
        Nat.odd_iff.mp s.odd.1,Nat.odd_iff.mp s.ob,one_mul,mul_one] at he
      omega
    · intro i hi
      obtain ⟨d,g,s⟩ := steps i hi
      obtain ⟨D,G,t⟩ := steps (i+1) (by omega)
      exact pair_of_steps s t
  obtain ⟨i,hi⟩ := hh.small_tail
  obtain ⟨j,hj,_,ht⟩ := forced_word hx hd h (T := i) (fun k hk => (hi _ hk).trans (by decide))
  have he : U x (j+2) = 16 := ht.cycle 2
  have := hi (j+2) (by omega)
  omega

theorem terminate_of_three_primes_per_window (hx : x ∈ Set.Ioo 0 1) (hd : Odd x.den)
    (hr : ∀ i ≥ N, U x (i+1) ≤ U x i + 3)
    (hs : ∀ i ≥ N, (U x i * U x (i+1) * U x (i+2)).primeFactors.card ≤ 3) :
    greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0 :=
  terminate_of_windows hx hd (N := N) (fun i hi => Or.inl (hr i hi))
    (fun i hi _ _ _ => hs i hi)

end OddGreedy.R3

#print axioms OddGreedy.R3.terminate_of_windows
#print axioms OddGreedy.R3.terminate_of_three_primes_per_window

