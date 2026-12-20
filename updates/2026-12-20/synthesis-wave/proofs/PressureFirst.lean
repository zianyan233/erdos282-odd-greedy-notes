import Pressure
import PincerLoss
import Rounded

/-!
# Almost one distinct later split choice per initial denominator prime

Simultaneous first losses can account for only logarithmically many
primes. A pair that survives from k to i bounds the entire gain by CRT.
If they both disappear at i, the new height is below the height at k
by a factor exponential in the number of primes lost together.
-/

open Finset Filter Erdos282 OddAudit OddSynthesis OddGreedy.Source.Pincer
namespace OddGreedy.Pressure

variable {a b d g : ℕ → ℕ} {p q n i j k T : ℕ}

/-- Prime divisors above three that have persisted since n. -/
noncomputable def live (b : ℕ → ℕ) (n i : ℕ) : Finset ℕ := by
  classical
  exact (b n).primeFactors.filter (fun p => 3 < p ∧ ∀ j, n ≤ j → j ≤ i → p ∣ b j)

noncomputable def removed (b : ℕ → ℕ) (n i : ℕ) := live b n i \ live b n (i+1)

noncomputable def singles (b : ℕ → ℕ) (n T : ℕ) :=
  (Ico n T).filter (fun i => (removed b n i).card = 1)

theorem mem_live : p ∈ live b n i ↔ p ∈ (b n).primeFactors ∧
    3 < p ∧ ∀ j, n ≤ j → j ≤ i → p ∣ b j := by
  classical
  exact mem_filter

private theorem subset_live : live b n (i+1) ⊆ live b n i := by
  intro p hp
  obtain ⟨hp,hl,hm⟩ := mem_live.mp hp
  exact mem_live.mpr ⟨hp,hl,fun j hj hj' => hm j hj (by omega)⟩

theorem removed_wipe (h : Trace a b d g) (hn : n ≤ i)
    (hp : p ∈ removed b n i) : Wipe b g i p := by
  obtain ⟨hp,hout⟩ := mem_sdiff.mp hp
  obtain ⟨hp,hl,hf⟩ := mem_live.mp hp
  have hi := hf i hn le_rfl
  have gone : ¬ p ∣ b (i+1) := by
    intro hh
    apply hout
    refine mem_live.mpr ⟨hp,hl,?_⟩
    intro j hj hj'
    rcases eq_or_lt_of_le hj' with e|e
    · rwa [e]
    exact hf _ hj (by omega)
  have pr := prefixTrace h (i+1)
  have pp := Nat.prime_of_mem_primeFactors hp
  have hv := (pp.dvd_iff_one_le_factorization (pr.bpos i (by omega)).ne').mp hi
  have hz := mt (pp.dvd_iff_one_le_factorization (pr.bpos _ le_rfl).ne').mpr gone
  have hc := Budget.loss_price pr (Nat.lt_succ_self i) pp hv (by omega)
  exact ⟨(pp.pow_dvd_iff_le_factorization (h.gpos i).ne').mpr (by omega),hi,gone⟩

theorem gain_live (h : Trace a b d g)
    (rise : ∀ j, n ≤ j → j < i → a (j+1) ≤ a j + 3)
    (hn : n ≤ k) (hk : k ≤ i) (hp : p ∈ live b n i) (hq : q ∈ live b n i)
    (hlt : p < q) : a i < a k + 3*p*q := by
  obtain ⟨hp,hl,hp'⟩ := mem_live.mp hp
  obtain ⟨hq,_,hq'⟩ := mem_live.mp hq
  have bpos := ((h.apos k).trans (h.proper k)).ne'
  by_contra! hi
  obtain ⟨t,ht,ht',hm,_⟩ := barrier h (fun j hj hj' => rise j (hn.trans hj) hj') hk hi
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hp' _ hn hk,bpos⟩)
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,hq' _ hn hk,bpos⟩) hl hlt
  exact hm.elim (fun hh => hh (hp' t (hn.trans ht) ht')) (fun hh => hh (hq' t (hn.trans ht) ht'))

private theorem expensive (h : Trace a b d g) (hn : n ≤ i) :
    4^(removed b n i).card ≤ g i := by
  have sub : removed b n i ⊆ (g i).primeFactors := by
    intro p hp
    have hs := (removed_wipe h hn hp).1
    have pp := Nat.prime_of_mem_primeFactors (mem_live.mp (mem_sdiff.mp hp).1).1
    exact Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p (by decide : 2 ≠ 0)).trans hs,
      (h.gpos i).ne'⟩
  have hd : (∏ p ∈ removed b n i, p) ∣ g i :=
    (prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans (Nat.prod_primeFactors_dvd _)
  apply le_trans _ (Nat.le_of_dvd (h.gpos i) hd)
  rw [← prod_const]
  exact prod_le_prod' fun p hp => (mem_live.mp (mem_sdiff.mp hp).1).2.1

theorem collision (h : Trace a b d g)
    (rise : ∀ j, n ≤ j → j < i → a (j+1) ≤ a j + 3)
    (hn : n ≤ k) (hk : k ≤ i) (many : 2 ≤ (removed b n i).card) :
    (removed b n i).card + Nat.log 2 (a (i+1)) ≤ Nat.log 2 (a k) := by
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp many
  have pair : ∃ p ∈ removed b n i, ∃ q ∈ removed b n i, p < q := by
    rcases lt_or_gt_of_ne ne with e|e
    · exact ⟨p,hp,q,hq,e⟩
    · exact ⟨q,hq,p,hp,e⟩
  obtain ⟨p,hp,q,hq,hlt⟩ := pair
  have lp := (mem_sdiff.mp hp).1
  have lq := (mem_sdiff.mp hq).1
  have cap := gain_live h rise hn hk lp lq hlt
  have pp := Nat.prime_of_mem_primeFactors (mem_live.mp lp).1
  have pq := Nat.prime_of_mem_primeFactors (mem_live.mp lq).1
  have hcop := (Nat.coprime_primes pp pq).mpr hlt.ne
  have hdiv := ((hcop.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd
    (removed_wipe h (hn.trans hk) hp).1 (removed_wipe h (hn.trans hk) hq).1
  have price := Nat.le_of_dvd (h.gpos i) hdiv
  have gap := (h.step i).gap
  have small : g i < a i := by
    have := Nat.mul_le_mul_left (g i) (h.two (i+1))
    omega
  have pq6 : 6 ≤ p*q := by
    have := (mem_live.mp lp).2.1
    nlinarith
  have half : a i ≤ 2*a k := by
    have aux : 6*(p*q) ≤ p^2*q^2 := by
      rw [← mul_pow,sq]
      exact Nat.mul_le_mul_right _ pq6
    linarith
  have cost : 4*2^(removed b n i).card ≤ g i := by
    apply le_trans _ (expensive h (hn.trans hk))
    rw [show (4:ℕ)=2^2 by decide, ← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add]
  have hc := Nat.mul_le_mul cost (Nat.pow_log_le_self 2 (h.apos (i+1)).ne')
  linarith

private theorem accounting (h : Trace a b d g) (hn : n ≤ T)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j + 3) :
    ∃ k, n ≤ k ∧ k ≤ T ∧ (live b n n).card + Nat.log 2 (a k) ≤
      (live b n T).card + (singles b n T).card + Nat.log 2 (a n) := by
  induction T, hn using Nat.le_induction with
  | base => exact ⟨n,le_rfl,le_rfl,by omega⟩
  | succ i hi ih =>
    have up : ∀ j, n ≤ j → j < i → a (j+1) ≤ a j + 3 :=
      fun j hj hj' => rise j hj (by omega)
    obtain ⟨k,hk,hk',hb⟩ := ih up
    have he : (removed b n i).card + (live b n (i+1)).card = (live b n i).card :=
      card_sdiff_add_card_eq_card subset_live
    have hs : (singles b n (i+1)).card = (singles b n i).card +
        (if (removed b n i).card = 1 then 1 else 0) := by
      have nt : i ∉ singles b n i := fun ht =>
        (lt_irrefl i) ((mem_Ico.mp (mem_filter.mp ht).1).2)
      unfold singles at *
      rw [Nat.Ico_succ_right_eq_insert_Ico hi,filter_insert]
      split <;> simp [nt]
    by_cases hh : 2 ≤ (removed b n i).card
    · have := collision h up hk hk' hh
      exact ⟨i+1,by omega,le_rfl,by split at hs <;> omega⟩
    exact ⟨k,hk,by omega,by split at hs <;> omega⟩

/-- Only the initial numerator, on a logarithmic scale, can pay for
multiple first losses. All but one prime above three must be lost. -/
theorem first_losses (h : Trace a b d g)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j + 3)
    (time : n ≤ T) (high : a n + 3*b n ≤ a T) :
    (b n).primeFactors.card ≤ (singles b n T).card + Nat.log 2 (a n) + 2 := by
  have avoid (p q) (hp : p ∈ live b n T) (hq : q ∈ live b n T) (lt : p < q) : False := by
    have hp' := (mem_live.mp hp).1
    have hq' := (mem_live.mp hq).1
    have cop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp')
      (Nat.prime_of_mem_primeFactors hq')).mpr lt.ne
    have hh := Nat.le_of_dvd ((h.apos n).trans (h.proper n))
      (cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp') (Nat.dvd_of_mem_primeFactors hq'))
    have cap := gain_live h rise le_rfl time hp hq lt
    rw [mul_assoc 3] at cap
    omega
  have final : (live b n T).card ≤ 1 := card_le_one.mpr fun p hp q hq =>
    le_antisymm (le_of_not_gt (avoid q p hq hp)) (le_of_not_gt (avoid p q hp hq))
  have sub : (b n).primeFactors ⊆ insert 3 (live b n n) := by
    intro p hp
    obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have h₂ : p ≠ 2 := fun he => Nat.not_even_iff_odd.mpr (h.step n).ob
      (even_iff_two_dvd.mpr (he ▸ hd))
    by_cases he : p = 3
    · exact mem_insert.mpr (.inl he)
    have := pp.two_le
    exact mem_insert.mpr (.inr (mem_live.mpr ⟨hp,by omega,
      fun j hj hj' => by rwa [show j = n by omega]⟩))
  have hc := (card_le_card sub).trans (card_insert_le _ _)
  obtain ⟨_,_,_,hk⟩ := accounting h time rise
  omega

/-- An upper bound for prime powers in [n,T), counting primes as powers.
There is no averaging of the cuts and no correlation assumption. -/
theorem power_interval (h : Trace a b d g) (hd : 5 ≤ d 0) (late : a 0 + 5 ≤ n)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j + 3)
    (time : n ≤ T) (high : a n + 3*b n ≤ a T) :
    powers d T + (b n).primeFactors.card + n ≤
      T + powers d n + Nat.log 2 (a n) + 2 := by
  let P := (Ico n T).filter fun j => (d j).primeFactors.card = 1
  have sub : P ∪ singles b n T ⊆ Ico n T :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have dis : Disjoint P (singles b n T) := by
    apply disjoint_left.mpr
    intro j hj hm
    obtain ⟨ht,hc⟩ := mem_filter.mp hj
    obtain ⟨hn,hj'⟩ := mem_Ico.mp ht
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (removed b n j).card by
      rw [(mem_filter.mp hm).2]; decide)
    have pp := Nat.prime_of_mem_primeFactors (mem_live.mp (mem_sdiff.mp hp).1).1
    have hw := removed_wipe h hn hp
    have pr := prefixTrace h T
    have he := erased pr hj' (h.two _) (tall_label pr hd hj' (late.trans hn)) pp hw.2.1 hw.2.2
    have := (mem_filter.mp he).2.1
    omega
  have hs := card_le_card sub
  rw [card_union_of_disjoint dis,Nat.card_Ico] at hs
  have hc : (range T).filter (fun j => (d j).primeFactors.card = 1) ⊆
      (range n).filter (fun j => (d j).primeFactors.card = 1) ∪ P := by
    intro j hj
    obtain ⟨hT,he⟩ := mem_filter.mp hj
    rcases lt_or_ge j n with hn|hn
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_range.mpr hn,he⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨hn,mem_range.mp hT⟩,he⟩))
  have hu := (card_le_card hc).trans (card_union_le _ _)
  have := first_losses h rise time high
  unfold powers
  omega

variable {x : ℚ} {t : ℕ}

theorem upstream_power_interval (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (late : A x 8 0 + 5 ≤ n) (ht : n + A x 8 0 ≤ 2^t)
    (rise : ∀ j, n ≤ j → j < T → A x 8 (j+1) ≤ A x 8 j + 3)
    (time : n ≤ T) (high : A x 8 n + 3*B x 8 n ≤ A x 8 T) :
    powers (labels x) T + (B x 8 n).primeFactors.card + n ≤
      T + powers (labels x) n + Nat.log 2 (A x 8 n) + 2 ∧
    powers (labels x) T + 2*n ≤
      T + powers (labels x) n + Nat.log 2 (A x 8 n) + t + 3 ∧
    OddBudget.mass (labels x) n + T ≤
      OddBudget.mass (labels x) T + Nat.log 2 (A x 8 n) + t + 3 := by
  obtain ⟨g,h,_⟩ := upstream_rounded hx ho (by decide : 6 ≤ 8) bad
  obtain ⟨_,hd,_,_⟩ := actual hx ho bad
  have hl : n ≤ (B x 8 n).primeFactors.card + (t+1) :=
    (upstream_loss hx ho bad late ht rise time high).1
  change Trace (A x 8) (B x 8) (labels x) g at h
  have hb := power_interval h hd late rise time high
  have hn := split_mass h n
  have hT := split_mass h T
  have hu : surplus (labels x) n ≤ surplus (labels x) T :=
    sum_le_sum_of_subset (range_mono time)
  exact ⟨hb,by omega,by omega⟩

/-- A single interval containing too many prime-power choices proves termination. -/
theorem terminate_of_many_powers (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (late : A x 8 0 + 5 ≤ n) (ht : n + A x 8 0 ≤ 2^t)
    (rise : ∀ j, n ≤ j → j < T → A x 8 (j+1) ≤ A x 8 j + 3)
    (time : n ≤ T) (high : A x 8 n + 3*B x 8 n ≤ A x 8 T)
    (many : T + powers (labels x) n + Nat.log 2 (A x 8 n) + t + 3 <
      powers (labels x) T + 2*n) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  by_contra bad
  exact many.not_ge (upstream_power_interval hx ho bad late ht rise time high).2.1

#print axioms collision
#print axioms first_losses
#print axioms power_interval
#print axioms upstream_power_interval
#print axioms terminate_of_many_powers
end OddGreedy.Pressure
