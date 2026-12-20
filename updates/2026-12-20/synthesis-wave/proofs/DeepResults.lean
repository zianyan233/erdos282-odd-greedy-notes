import DeepAdaptive

/-!
# Boundedness from erasure size or numerator ratios

The positive numerator guard allows the persistent divisor test to stop
when the actual remainder vanishes. Setting D to one removes this test.
-/

open Finset Filter Erdos282 OddAudit OddAudit.GeminiLogLog OddGreedy.Burn
namespace OddGreedy.Deep
variable {a b d g E : ℕ → ℕ} {p q w C F H N D s K : ℕ} {x : ℚ}

theorem bounded_of_loss_size (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (hD : 0 < D) (hq : 0 < q) (rate : p*D.totient+2*w*D < 2*q*D)
    (base : ∀ j ≥ N, 0 < A x s j → D ∣ B x s j)
    (mono : Monotone E) (adv : Advances (A x s) E p q C N)
    (pay : Affordable (A x s) E F H N)
    (loss : LossBound (A x s) (B x s) w q C N) : ∃ M, ∀ i, A x s i ≤ M := by
  by_contra hu
  obtain ⟨d,g,h⟩ := upstream hx ho (survives hu) hs
  obtain ⟨n,i,T,y,hn,_,_,ni,it,mem,pers,gone,_,big⟩ :=
    forced hx hu h hD hq rate (fun j hj => base j hj (h.apos j)) mono adv pay 0
  have cost := loss i (hn.trans ni) y (Nat.prime_of_mem_primeFactors mem)
    (pers i ni le_rfl) gone
  exact big.not_ge (cost.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left w (ll_mono (peak_mono (A x s) it.le))) _))

theorem bounded_of_ratios (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rate : p+2*w < 2*q) (mono : Monotone E)
    (adv : Advances (A x s) E p q C N) (pay : Affordable (A x s) E F H N)
    (floor' : ∀ i ≥ N, q*ll (A x s i / A x s (i+1)) ≤ w*ll (peak (A x s) i)+C) :
    ∃ M, ∀ i, A x s i ≤ M := by
  by_contra hu
  obtain ⟨_,_,h⟩ := upstream hx ho (survives hu) hs
  apply hu
  exact bounded_of_loss_size hx ho hs (by decide : 0 < 1) (by omega)
    (by simpa using rate) (fun _ _ _ => one_dvd _) mono adv pay (loss_of_ratios h floor')

theorem leaks_of_bounded_price
    (cost : ∀ i ≥ N, ∀ y : ℕ, y.Prime → y ∣ b i → ¬ y ∣ b (i+1) → y ≤ K)
    (n T : ℕ) (hn : N ≤ n) :
    (leaks b n T).card ≤ K+1 := by
  classical
  have sub : leaks b n T ⊆ range (K+1) := by
    intro y hy
    obtain ⟨mem,j,nj,_,gone⟩ := mem_filter.mp hy
    apply mem_range.mpr
    by_contra! high
    apply gone

    have persist (i) (hi : n ≤ i) : y ∣ b i := by
      induction i, hi using Nat.le_induction with
      | base => exact Nat.dvd_of_mem_primeFactors mem
      | succ i hi ih =>
        by_contra out
        have := cost i (hn.trans hi) y (Nat.prime_of_mem_primeFactors mem) ih out
        omega
    exact persist j nj
  exact (card_le_card sub).trans (card_range _).le

theorem bounded_of_steps (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rate : p+w < q) (mono : Monotone E)
    (up : ∀ i ≥ N, q*(A x s (i+1)-A x s i) ≤ p*ll (A x s i)+C+q*(E (i+1)-E i))
    (pay : Affordable (A x s) E F H N)
    (down : ∀ i ≥ N, q*ll (A x s i / A x s (i+1)) ≤ w*ll (A x s i)+C) :
    ∃ M, ∀ i, A x s i ≤ M := by
  by_contra hu
  obtain ⟨_,_,h⟩ := upstream hx ho (survives hu) hs
  apply hu
  apply bounded_of_ratios (p := 2*p) (w := w) (q := q) (C := 2*C)
    hx ho hs (by omega) mono _ pay
  · intro i hi
    have := down i hi
    have := Nat.mul_le_mul_left w (ll_mono (to_peak (A x s) (le_refl i)))
    omega
  apply of_singles h mono
  intro i hi
  exact (up i hi).trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left p (ll_mono (to_peak (A x s) (show i ≤ i+1 by omega)))) _) _)

theorem bounded_at_one (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (mono : Monotone E)
    (up : ∀ i ≥ N, A x s (i+1)-A x s i ≤ ll (A x s i)+C+(E (i+1)-E i))
    (pay : Affordable (A x s) E F H N)
    (down : ∀ i ≥ N, A x s i / A x s (i+1) ≤ K) :
    ∃ M, ∀ i, A x s i ≤ M := by
  by_contra hu
  obtain ⟨_,_,h⟩ := upstream hx ho (survives hu) hs
  apply hu
  have loss (i) (hi : N ≤ i) (y : ℕ) (pp : y.Prime)
      (dv : y ∣ B x s i) (gone : ¬ y ∣ B x s (i+1)) : y ≤ K :=
    (loss_floor h pp dv gone).trans (down i hi)
  apply bounded_endpoint (C := 2*C) hx ho hs mono _ pay (K := K+1)
    (fun n T hn _ => leaks_of_bounded_price loss n T hn)
  apply of_singles (p := 1) h mono
  intro i hi
  have := up i hi
  have := ll_mono (to_peak (A x s) (show i ≤ i+1 by omega))
  omega

end OddGreedy.Deep
