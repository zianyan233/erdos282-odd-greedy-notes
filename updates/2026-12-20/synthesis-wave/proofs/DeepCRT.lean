import BurnJoint

/-!
# Reusing the primes of a fixed divisor

Only offsets coprime to D need a new prime. The resulting block repeats
modulo the original denominator even if other factors later disappear.
-/

open Finset OddAudit
namespace OddGreedy.Deep
variable {a b d g : ℕ → ℕ} {D k n T : ℕ}

theorem uncovered (hD : 0 < D) (k : ℕ) :
    ((range (k*D)).filter (D.Coprime ·)).card ≤ k * D.totient := by
  rw [Nat.totient_eq_card_coprime, ← card_range k, ← card_product, card_range k]
  apply card_le_card_of_injOn (fun i => (i / D, i % D))
  · intro i hi
    obtain ⟨lt,cop⟩ := mem_filter.mp hi
    refine mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hD).mpr (mem_range.mp lt)),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hD),?_⟩⟩
    exact (Nat.coprime_add_mul_left_right D (i % D) (i / D)).mp
      (by rw [Nat.mod_add_div]; exact cop)
  intro i _ j _ e
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
  exact (Nat.mod_add_div i D).symm.trans (by rw [h₁,h₂,Nat.mod_add_div])

theorem fill (D : ℕ) (I S : Finset ℕ) (size : I.card ≤ S.card)
    (good : ∀ p ∈ S, Nat.Prime p ∧ ¬ p ∣ D) :
    ∃ z, D ∣ z ∧ ∀ i ∈ I, ∃ p ∈ S, p ∣ z+i := by
  induction I using Finset.induction_on generalizing S with
  | empty => exact ⟨0,dvd_zero _,by simp⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at size
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨pp,nd⟩ := good p hp
    obtain ⟨w,hw,old⟩ := ih (S.erase p)
      (by rw [card_erase_of_mem hp]; omega)
      (fun q hq => good q (mem_of_mem_erase hq))
    let P := ∏ q ∈ S.erase p, q
    have cop : (D*P).Coprime p := by
      refine (pp.coprime_iff_not_dvd.mpr nd).symm.mul_left (Nat.Coprime.prod_left ?_)
      intro q hq
      exact (Nat.coprime_primes (good q (mem_of_mem_erase hq)).1 pp).mpr
        (mem_erase.mp hq).1
    let c := Nat.chineseRemainder cop w (p-i%p)
    refine ⟨c.val,(c.prop.1.dvd_iff (dvd_mul_right D P)).mpr hw,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|mem
    · refine ⟨p,hp,((c.prop.2.add_right j).dvd_iff dvd_rfl).mpr ?_⟩
      have := Nat.mod_lt j pp.pos
      refine ⟨1+j/p,?_⟩
      rw [mul_add,mul_one]
      have := Nat.div_add_mod j p
      omega
    obtain ⟨q,hq,dv⟩ := old j mem
    have qP : q ∣ P := dvd_prod_of_mem _ hq
    exact ⟨q,mem_of_mem_erase hq,((c.prop.1.add_right j).dvd_iff
      (dvd_mul_of_dvd_right qP D)).mpr dv⟩

/-- Only primes present at the cut are charged, and each at most once. -/
noncomputable def leaks (b : ℕ → ℕ) (n T : ℕ) : Finset ℕ := by
  classical
  exact (b n).primeFactors.filter (fun p => ∃ j, n ≤ j ∧ j ≤ T ∧ ¬ p ∣ b j)

theorem block (h : Trace a b d g) (time : n ≤ T)
    (hD : 0 < D) (base : ∀ j, n ≤ j → j ≤ T → D ∣ b j)
    (size : k*D.totient + D.primeFactors.card + (leaks b n T).card ≤
      (b n).primeFactors.card) :
    ∃ u < b n, ∀ r < k*D, ∃ p, p.Prime ∧ p ∣ u+r ∧ ∀ j, n ≤ j → j ≤ T → p ∣ b j := by
  classical
  let S := (b n).primeFactors \ (D.primeFactors ∪ leaks b n T)
  have good (p) (hp : p ∈ S) : Nat.Prime p ∧ ¬ p ∣ D := by
    obtain ⟨mem,exc⟩ := mem_sdiff.mp hp
    have pp := Nat.prime_of_mem_primeFactors mem
    exact ⟨pp,fun dv => exc (mem_union.mpr (.inl (Nat.mem_primeFactors.mpr ⟨pp,dv,hD.ne'⟩)))⟩
  have pers (p) (hp : p ∈ S) (j) (hj : n ≤ j) (ht : j ≤ T) : p ∣ b j := by
    obtain ⟨mem,exc⟩ := mem_sdiff.mp hp
    exact of_not_not fun nd => exc (mem_union.mpr (.inr
      (mem_filter.mpr ⟨mem,j,hj,ht,nd⟩)))
  have many : k*D.totient ≤ S.card := by
    have := card_union_le D.primeFactors (leaks b n T)
    exact le_trans (by omega) (le_card_sdiff _ _)
  obtain ⟨z,hz,div⟩ := fill D _ S ((uncovered hD k).trans many) good
  refine ⟨z % b n,Nat.mod_lt _ ((h.apos n).trans (h.proper n)),?_⟩
  intro r hr
  have mv (p) (pd : p ∣ b n) : p ∣ z % b n + r ↔ p ∣ z + r :=
    ((show z % b n ≡ z [MOD b n] by simp [Nat.ModEq]).add_right r).dvd_iff pd
  by_cases cop : D.Coprime r
  · obtain ⟨p,hp,dv⟩ := div r (mem_filter.mpr ⟨mem_range.mpr hr,cop⟩)
    exact ⟨p,(good p hp).1,(mv p (pers p hp n le_rfl time)).mpr dv,pers p hp⟩
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (Nat.coprime_iff_gcd_eq_one.not.mp cop)
  have pdD := pd.trans (Nat.gcd_dvd_left D r)
  exact ⟨p,pp,(mv p (pdD.trans (base n le_rfl time))).mpr
    (dvd_add (pdD.trans hz) (pd.trans (Nat.gcd_dvd_right D r))),
    fun j hj ht => pdD.trans (base j hj ht)⟩

end OddGreedy.Deep
