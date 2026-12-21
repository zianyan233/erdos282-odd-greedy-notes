import Precision

/-!
# Distinct products of shifted power residues and their prime witnesses
-/

namespace OddGreedy.PowerTest.Signal
open Box42 Returns Finset
set_option maxHeartbeats 1800000

def Unpredictable (p : ℕ) (X : ℕ → ℕ) :=
  ∀ N u : ℕ, 0 < u → ∃ i ≥ N, ¬ X i ≡ X (8*u+i) [MOD p]

variable {p : ℕ} {X : ℕ → ℕ}

/-- No deterministic rule on any finite suffix of the history can
reproduce every next value after some cutoff. -/
theorem collision (hp : 0 < p) (ha : Unpredictable p X) (N m : ℕ) :
    ∃ i j : ℕ, N ≤ i ∧ i < j ∧ i%8 = j%8 ∧
    (∀ k < m, X (i+k) ≡ X (j+k) [MOD p]) ∧ ¬ X (i+m) ≡ X (j+m) [MOD p] := by
  let windows (n : ℕ) (k : Fin m) : Fin p := ⟨X (N+8*n+k.val)%p, Nat.mod_lt _ hp⟩
  obtain ⟨v,w,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite windows
  have ex : ∃ u t, u < t ∧ windows u = windows t := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨v,w,h,e⟩
    · exact ⟨w,v,h,e.symm⟩
  obtain ⟨u,t,lt,eq⟩ := ex
  by_contra! det
  have forever (k : ℕ) : X (N+8*u+k) ≡ X (N+8*t+k) [MOD p] := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hkm : k < m
      · exact congrArg Fin.val (congrFun eq ⟨k,hkm⟩)
      have forced := det (N+8*u+(k-m)) (N+8*t+(k-m)) (by omega) (by omega) (by omega)
        (fun j hj => by
          rw [Nat.add_assoc (N+8*u),Nat.add_assoc (N+8*t)]
          exact ih _ (by omega))
      rwa [show N+8*u+(k-m)+m = N+8*u+k by omega,
        show N+8*t+(k-m)+m = N+8*t+k by omega] at forced
  obtain ⟨i,hi,hn⟩ := ha (N+8*u) (t-u) (by omega)
  apply hn
  simpa only [show N+8*u+(i-(N+8*u)) = i by omega,
    show N+8*t+(i-(N+8*u)) = 8*(t-u)+i by omega] using forever (i-(N+8*u))

def windowProd (X : ℕ → ℕ) (S : Finset ℕ) (n : ℕ) := ∏ j ∈ S, X (n+j)

/-- Distinct shift patterns cannot agree up to a fixed multiplier.
Here the last index occurs on the left only. -/
theorem distinguish (hp : 0 < p) (ha : Unpredictable p X)
    (hc : ∀ i, p.Coprime (X i)) (S T : Finset ℕ) {m : ℕ} (hm : m ∈ S)
    (hs : ∀ j ∈ S, j ≤ m) (ht : ∀ j ∈ T, j < m)
    (N v : ℕ) :
    ∃ i ≥ N, ¬ windowProd X S i ≡ v * windowProd X T i [MOD p] := by
  by_contra! h
  obtain ⟨i,j,hi,hj,_,match',diff⟩ := collision hp ha N m
  have hT : windowProd X T i ≡ windowProd X T j [MOD p] :=
    Nat.ModEq.prod fun k hk => match' k (ht k hk)
  have hS : windowProd X (S.erase m) i ≡ windowProd X (S.erase m) j [MOD p] := by
    apply Nat.ModEq.prod
    intro k hk
    obtain ⟨ne,mem⟩ := mem_erase.mp hk
    exact match' k (lt_of_le_of_ne (hs k mem) ne)
  have all := (h i hi).trans ((hT.mul_left v).trans (h j (by omega)).symm)
  unfold windowProd at all
  rw [← prod_erase_mul _ _ hm,← prod_erase_mul S (fun k => X (j+k)) hm] at all
  have hu : p.Coprime (windowProd X (S.erase m) i) :=
    Nat.Coprime.prod_right (fun _ _ => hc _)
  exact diff (Nat.ModEq.cancel_left_of_coprime hu.gcd_eq_one
    (all.trans (hS.symm.mul_right _)))

/-- Detect a prime at its full exponent, so that a power invisible
to the chosen residue map cannot serve as a witness. -/
theorem detect {d e : ℕ} (hd : 0 < d) (hne : ¬ d^e ≡ 1 [MOD p]) :
    ∃ q, q.Prime ∧ q ∣ d ∧ ¬ (q^d.factorization q)^e ≡ 1 [MOD p] := by
  by_contra! h
  apply hne
  have hf : ∏ q ∈ d.primeFactors, q^d.factorization q = d := by
    simpa only [Finsupp.prod,Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hd.ne'
  have hs : (∏ q ∈ d.primeFactors, (q^d.factorization q)^e) ≡
      (∏ _q ∈ d.primeFactors, (1:ℕ)) [MOD p] := by
    apply Nat.ModEq.prod
    intro q hq
    obtain ⟨hp,hu,_⟩ := Nat.mem_primeFactors.mp hq
    exact h q hp hu
  rwa [Finset.prod_pow,hf,Finset.prod_const_one] at hs

theorem odd_power {d e q : ℕ} (hp : p.Prime) (he : p-1 = 2*e) (hq : p.Coprime q)
    (hx : ¬ (q^d)^e ≡ 1 [MOD p]) : Odd d ∧ ¬ q^e ≡ 1 [MOD p] := by
  constructor
  · by_contra ho
    have hn : Even d := Nat.not_odd_iff_even.mp ho
    obtain ⟨k,hk⟩ := hn
    have h := Nat.ModEq.pow_totient hq.symm
    rw [Nat.totient_prime hp,he] at h
    apply hx
    rw [← pow_mul,show d*e = 2*e*k by rw [hk]; ring,pow_mul]
    simpa only [one_pow] using h.pow k
  · intro h
    apply hx
    rw [← pow_mul,mul_comm,pow_mul]
    simpa only [one_pow] using h.pow d

variable {r : ℕ} {b : ℕ → ℕ}

theorem code (hr : r < 5) (hb : Path (cycle r) b) :
    Unpredictable (primeAt r) (readout r b) ∧
    ∀ i, (primeAt r).Coprime (readout r b i) := by
  constructor
  · intro N u hu
    obtain ⟨i,hi,hs,h⟩ := mismatch hr hb N u hu
    have hs' : pick r (8*u+i) := by unfold pick; rw [Box42.phase]; exact hs
    exact ⟨i,hi,by rw [readout,readout,if_pos hs,if_pos hs']; exact h⟩
  · intro i
    rw [readout]
    split
    · exact (unitD hr hb i).pow_right _
    · exact Nat.coprime_one_right _

theorem raw_code (hr : r < 5) (hb : Path (cycle r) b) :
    Unpredictable (primeAt r) (fun i => choice r b i ^ exponent r) ∧
    ∀ i, (primeAt r).Coprime (choice r b i ^ exponent r) := by
  refine ⟨?_,fun i => (unitD hr hb i).pow_right _⟩
  intro N u hu
  obtain ⟨i,hi,_,h⟩ := mismatch hr hb N u hu
  exact ⟨i,hi,h⟩

theorem fresh (hr : r < 5) (hb : Path (cycle r) b) (i : ℕ) :
    (choice r b i).Coprime (b i) := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  have ha := Nat.gcd_dvd_left (choice r b i) (b i)
  have hd := Nat.gcd_dvd_right (choice r b i) (b i)
  have he := (label hr hb i).2.1
  have hx : (choice r b i).gcd (b i) ∣ cycle r (i+1) := (Nat.dvd_add_iff_right hd).mpr
    (he ▸ dvd_mul_of_dvd_right ha (cycle r i) :
      (choice r b i).gcd (b i) ∣ b i + cycle r (i+1))
  have hy := dvd_mul_of_dvd_right ha (b i)
  rw [← (label hr hb i).2.2] at hy
  exact Nat.eq_one_of_dvd_one ((pathLocal hr hb (i+1)).gcd_eq_one ▸ Nat.dvd_gcd hy hx)

def Mark (r d q : ℕ) :=
  q.Prime ∧ q ∣ d ∧ ¬ (q^d.factorization q)^exponent r ≡ 1 [MOD primeAt r]

/-- Every lag has arbitrarily late unequal symbols on a selected
edge. One of the choices then carries a new prime of the indicated type. -/
theorem lag_prime (hr : r < 5) (hb : Path (cycle r) b) (N u : ℕ) (hu : 0 < u) :
    ∃ i ≥ N, pick r i ∧ ¬ (choice r b i)^exponent r ≡
      (choice r b (8*u+i))^exponent r [MOD primeAt r] ∧
      ∃ j q, (j=i ∨ j=8*u+i) ∧ Mark r (choice r b j) q ∧
        (∀ t ≤ j, ¬ q ∣ b t) ∧ (∀ t, j < t → q ∣ b t) := by
  obtain ⟨i,hi,hs,h⟩ := mismatch hr hb N u hu
  refine ⟨i,hi,hs,h,?_⟩
  have ex : ∃ j, (j=i ∨ j=8*u+i) ∧ ¬ choice r b j ^ exponent r ≡ 1 [MOD primeAt r] := by
    by_cases hi' : choice r b i ^ exponent r ≡ 1 [MOD primeAt r]
    · exact ⟨8*u+i,Or.inr rfl,fun he => h (hi'.trans he.symm)⟩
    · exact ⟨i,Or.inl rfl,hi'⟩
  obtain ⟨j,hj,ne⟩ := ex
  obtain ⟨q,hq,hd,hpow⟩ := detect (by have := (label hr hb j).1; omega) ne
  refine ⟨j,q,hj,⟨hq,hd,hpow⟩,?_,?_⟩
  · intro t ht hqt
    exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt hd
      (hqt.trans (pathDivides hr hb ht)) (fresh hr hb j)
  · intro t ht
    apply dvd_trans _ (pathDivides hr hb (show j+1 ≤ t from ht))
    rw [(label hr hb j).2.2]
    exact dvd_mul_of_dvd_right hd _

end OddGreedy.PowerTest.Signal
