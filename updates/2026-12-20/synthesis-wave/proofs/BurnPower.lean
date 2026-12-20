import BurnShift
import BurnCluster

/-!
# A small-product set of primes forces a power drop

A set of K old primes blocks a rise cap of K+1. At its first
disappearance the input height is controlled by the product of
the K primes, and the cancellation costs at least the square of
the smallest prime. The comparison below uses only natural powers.
-/

open Finset OddAudit OddSynthesis OddGreedy.Pressure
namespace OddGreedy.Burn

variable {a b d g : ℕ → ℕ} {Y n T p K v w r C P z A G : ℕ}

theorem price_drop (ha : 0 < A) (hp : 1 < p)
    (price : p^2 ≤ G) (gap : G*z < 2*A)
    (top : A ≤ (K+2)*P) (small : P^(v^K) ≤ p^(score v K))
    (rate' : score v K*w < 2*(w+r)*v^K)
    (large : (C*2^(w+r)*(K+2)^w)^(v^K) < p) :
    C*z^(w+r) < A^r := by
  by_contra! floor
  have cost : p^(2*(w+r)) * z^(w+r) ≤ (2*A)^(w+r) := by
    rw [pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left ((Nat.mul_le_mul_right z price).trans gap.le) _
  have h₁ : p^(2*(w+r)) * A^r ≤ C * 2^(w+r)*A^w * A^r := by
    calc
      _ ≤ p^(2*(w+r)) * (C*z^(w+r)) := Nat.mul_le_mul_left _ floor
      _ = C * (p^(2*(w+r)) * z^(w+r)) := by ring
      _ ≤ C * (2*A)^(w+r) := Nat.mul_le_mul_left _ cost
      _ = _ := by rw [mul_pow,pow_add A]; ring
  have h₂ := le_of_mul_le_mul_right h₁ (by positivity : 0 < A^r)
  have h₃ := h₂.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left top w))
  rw [mul_pow (K+2),← mul_assoc] at h₃
  have h₄ := Nat.pow_le_pow_left h₃ (v^K)
  rw [← pow_mul,mul_pow,← pow_mul P,mul_comm w,pow_mul P] at h₄
  have pos : 0 < p := by omega
  have h₅ := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small w)).trans_lt
    (Nat.mul_lt_mul_of_pos_right large (by positivity))
  rw [← pow_mul p,← pow_succ'] at h₅
  exact (h₄.trans_lt h₅).not_ge (Nat.pow_le_pow_right (by omega : 0 < p) rate')

/-- Select the first disappearance among the specified primes. -/
theorem first_in (h : Trace a b d g) (time : n ≤ T)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j+(K+1))
    (high : a n+(K+1)*b n ≤ a T)
    (S : Finset ℕ) (size : S.card = K) (hk : 2 ≤ K) (base : K+3 ≤ Y)
    (old : ∀ q ∈ S, q ∈ (b n).primeFactors ∧ Y ≤ q) :
    ∃ i, n ≤ i ∧ i < T ∧ a i < a n+(K+1)*(∏ q ∈ S, q) ∧
      ∃ q ∈ S, q ∈ load b Y n i := by
  obtain ⟨t,pt,dt⟩ := Nat.exists_prime_and_dvd (show K+1 ≠ 1 by omega)
  have tk := Nat.le_of_dvd (show 0 < K+1 by omega) dt
  let P := ∏ q ∈ S, q
  have dv : P ∣ b n := (prod_dvd_prod_of_subset _ _ (fun q => q)
    (fun q hq => (old q hq).1)).trans (Nat.prod_primeFactors_dvd _)
  have upper := Nat.mul_le_mul_left (K+1) (Nat.le_of_dvd ((h.apos n).trans (h.proper n)) dv)
  have hit : ∃ u, n ≤ u ∧ a n+(K+1)*P ≤ a u := ⟨T,time,by omega⟩
  let u := Nat.find hit
  have nu : n ≤ u ∧ a n+(K+1)*P ≤ a u := Nat.find_spec hit
  have ut : u ≤ T := Nat.find_min' hit ⟨time,by omega⟩
  have missing : ∃ j, n ≤ j ∧ j ≤ u ∧ ∃ q ∈ S, ¬ q ∣ b j := by
    by_contra! all
    have bd : a u < a n+t*P := sharp_gain h nu.1
      (fun j hj hj' => rise j hj (hj'.trans_le ut)) pt dt S (by omega)
      (fun q hq => ⟨Nat.prime_of_mem_primeFactors (old q hq).1,
        by have := (old q hq).2; omega,fun j hj hj' => all j hj hj' q hq⟩)
    have := Nat.mul_le_mul_right P tk
    omega
  let j := Nat.find missing
  obtain ⟨nj,ju,q,hq,lost⟩ : n ≤ j ∧ j ≤ u ∧ ∃ q ∈ S, ¬ q ∣ b j := Nat.find_spec missing
  obtain ⟨mem,le⟩ := old q hq
  have nj' : n < j := lt_of_le_of_ne nj (by
    intro e; rw [← e] at lost; exact lost (Nat.dvd_of_mem_primeFactors mem))
  refine ⟨j-1,by omega,by omega,lt_of_not_ge (fun he => Nat.find_min hit
    (show j-1 < u by omega) ⟨by omega,he⟩),q,hq,mem_sdiff.mpr ⟨?_,?_⟩⟩
  · refine mem_filter.mpr ⟨mem_live.mpr ⟨mem,by omega,?_⟩,le⟩
    intro i hi hi'
    by_contra gone
    exact Nat.find_min missing (show i < j by omega) ⟨hi,by omega,q,hq,gone⟩
  intro e
  exact lost ((mem_live.mp (mem_filter.mp e).1).2.2 j nj (by omega))

theorem force_drop (h : Trace a b d g) (time : n ≤ T)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j+(K+1))
    (high : a n+(K+1)*b n ≤ a T)
    (hk : 2 ≤ K) (base : K+3 ≤ Y) (cut : a n ≤ Y^2)
    (rate' : score v K*w < 2*(w+r)*v^K)
    (large : (C*2^(w+r)*(K+2)^w)^(v^K) < Y)
    (S : Finset ℕ) (size : S.card = K) (hp : Y ≤ p)
    (old : ∀ q ∈ S, q ∈ (b n).primeFactors ∧ p ≤ q)
    (small : (∏ q ∈ S, q)^(v^K) ≤ p^(score v K)) :
    ∃ i ∈ drops a n T Y C w r, ∃ q ∈ S, q ∈ load b Y n i := by
  obtain ⟨i,hi,ht,top,q,hq,mem⟩ := first_in h time rise high S size hk base
    (fun q hq => ⟨(old q hq).1,hp.trans (old q hq).2⟩)
  have pay := removed_wipe h hi (mem_load mem).1
  have price : p^2 ≤ g i :=
    (Nat.pow_le_pow_left (old q hq).2 2).trans (Nat.le_of_dvd (h.gpos i) pay.1)
  have tiny : g i < a i := by
    have := (h.step i).gap
    have := Nat.mul_le_mul_left (g i) (h.two (i+1))
    omega
  have height : Y^2 ≤ (∏ q ∈ S, q) := by
    apply (Nat.pow_le_pow_right (by omega : 0 < Y) hk).trans
    rw [← size,← prod_const]
    exact prod_le_prod' fun q hq => hp.trans (old q hq).2
  refine ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,ht⟩,
    (Nat.pow_le_pow_left hp 2).trans_lt (price.trans_lt tiny),?_⟩,q,hq,mem⟩
  apply price_drop (h.apos i) (by omega : 1 < p) price (h.step i).gap _ small rate'
    (large.trans_le hp)
  rw [show K+2=K+1+1 by omega,Nat.succ_mul]
  omega

end OddGreedy.Burn
