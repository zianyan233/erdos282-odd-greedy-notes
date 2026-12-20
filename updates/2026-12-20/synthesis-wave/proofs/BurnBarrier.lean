import BurnLogLog
import PressureFirst

/-!
# CRT barriers on intervals with persistent prime divisors

Shift the odd ladder by the product before halving. This yields consecutive
integers and removes both the parity endpoint error and the factor of two.
No hypothesis on downward jumps or on the cancellation factors is needed.
-/

open Finset OddAudit OddAudit.GeminiLogLog
namespace OddGreedy.Burn
variable {a b d g : ℕ → ℕ} {n T K : ℕ}

/-- Uncancelled steps can go down. -/
theorem uncancelled_drop : Forced.Step 5 13 2 39 3 1 := by
  constructor <;> decide

/-- A cancellation by three can leave more than one third of the input. -/
theorem cancelled_ratio : Forced.Step 5 9 2 9 3 3 ∧ 5 < 3*2 := by
  refine ⟨?_,by decide⟩
  constructor <;> decide

theorem consecutive (q : ℕ → ℕ) (k A₀ : ℕ)
    (prime : ∀ r < k, Nat.Prime (q r))
    (odd : ∀ r < k, Odd (q r))
    (inj : Set.InjOn q ↑(range k))
    (hP : Odd (∏ r ∈ range k, q r)) :
    let P := ∏ r ∈ range k, q r
    ∃ u, A₀ < u ∧ u ≤ A₀ + P ∧ ∀ r < k, q r ∣ u + r := by
  intro P
  obtain ⟨z,hz,hl,hu,hd⟩ := odd_crt_ladder q k (2*A₀+P) odd
    (fun r hr => (prime r hr).one_lt) (by
      intro r s hrs hs
      exact (Nat.coprime_primes (prime r (hrs.trans hs)) (prime s hs)).mpr
        (fun he => hrs.ne (inj (mem_range.mpr (hrs.trans hs)) (mem_range.mpr hs) he)))
  change z ≤ 2*A₀+P + 2*P at hu
  have ho : P % 2 = 1 := Nat.odd_iff.mp hP
  let u := (z-P)/2
  have he : 2*u+P = z := by unfold u; omega
  refine ⟨u,by omega,by omega,?_⟩
  intro r hr
  have dvdP : q r ∣ P := dvd_prod_of_mem q (mem_range.mpr hr)
  have cop := (Nat.coprime_primes (prime r hr) Nat.prime_two).mpr
    (show q r ≠ 2 by have := Nat.odd_iff.mp (odd r hr); omega)
  apply cop.dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_right dvdP).mpr
  rw [show P + 2*(u+r) = z + 2*r by omega]
  exact hd r hr

/-- Any set of at least K distinct primes persisting through the interval
bounds the total net gain by strictly less than their product. -/
theorem gain (h : Trace a b d g) (time : n ≤ T)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j + K)
    (S : Finset ℕ) (many : K ≤ S.card)
    (pers : ∀ p ∈ S, p.Prime ∧ ∀ j, n ≤ j → j ≤ T → p ∣ b j) :
    a T < a n + ∏ p ∈ S, p := by
  let q := fun r : ℕ => if hr : r < S.card then S.orderEmbOfFin rfl ⟨r,hr⟩ else 1
  have mem (r) (hr : r < S.card) : q r ∈ S := by
    simp only [q,dif_pos hr]
    exact S.orderEmbOfFin_mem _ _
  have inj : Set.InjOn q ↑(range S.card) := by
    intro r hr s hs he
    simp only [q,dif_pos (mem_range.mp hr),dif_pos (mem_range.mp hs)] at he
    exact congrArg Fin.val ((S.orderEmbOfFin rfl).injective he)
  have he : (range S.card).image q = S := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun r hr => mem _ (mem_range.mp hr)
    rw [card_image_of_injOn inj,card_range]
  have sub : S ⊆ (b n).primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(pers p hp).1,(pers p hp).2 _ le_rfl time,
      ((h.apos n).trans (h.proper n)).ne'⟩
  have dvdP : (∏ p ∈ S, p) ∣ b n :=
    (prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans (Nat.prod_primeFactors_dvd _)
  have hq : ∏ r ∈ range S.card, q r = ∏ p ∈ S, p := by
    exact (prod_image (f := fun p => p) inj).symm.trans (congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) he)
  have ho : Odd (∏ r ∈ range S.card, q r) := hq.symm ▸ (h.step n).ob.of_dvd_nat dvdP
  obtain ⟨u,low,high,div⟩ := consecutive q S.card (a n)
    (fun r hr => (pers _ (mem _ hr)).1)
    (fun r hr => (h.step n).ob.of_dvd_nat ((pers _ (mem _ hr)).2 _ le_rfl time)) inj ho
  rw [hq] at high
  suffices bd : ∀ j, n ≤ j → j ≤ T → a j < u from (bd T time le_rfl).trans_le high
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ => low
  | succ j hj ih =>
    intro ht
    have prev := ih (by omega)
    have up := rise _ hj ht
    by_contra! ge
    have hr : a (j+1)-u < S.card := by omega
    have hv := div _ hr
    rw [Nat.add_sub_of_le ge] at hv
    obtain ⟨pp,hp⟩ := pers _ (mem _ hr)
    exact Nat.not_coprime_of_dvd_of_dvd pp.one_lt hv (hp _ (by omega) ht) (h.step _).ab

/-- At most K-1 primes up to Y can persist when the net gain reaches Y^K. -/
theorem few (h : Trace a b d g) (time : n ≤ T)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j + K)
    {Y : ℕ} (high : a n + Y^K ≤ a T)
    (S : Finset ℕ) (pers : ∀ p ∈ S, p.Prime ∧ p ≤ Y ∧ ∀ j, n ≤ j → j ≤ T → p ∣ b j) :
    S.card < K := by
  by_contra! many
  obtain ⟨s,sub,eq⟩ := exists_subset_card_eq many
  have small := prod_le_pow_card s (fun p => p) Y (fun p hp => (pers p (sub hp)).2.1)
  rw [eq] at small
  have hg := gain h time rise s eq.ge (fun p hp => ⟨(pers p (sub hp)).1,(pers p (sub hp)).2.2⟩)
  omega

end OddGreedy.Burn
