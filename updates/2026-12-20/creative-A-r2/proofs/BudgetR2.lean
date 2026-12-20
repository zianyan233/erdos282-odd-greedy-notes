import UpstreamR2
import HeightR2

/-!
Weighted budgets on the actual distinct odd greedy remainders. The level
can vary with the horizon. The final theorem is a sufficient condition
for the exact conclusion in the pinned problem.
-/

namespace OddBudget
open OddGreedy.Forced OddAudit OddTrunc OddProjective Erdos282 Filter

variable {a b d g : ℕ → ℕ}

private lemma lcm_step (h : Trace a b d g) (i : ℕ) :
    b (i+1) ∣ (b i).lcm (d i) := by
  let z := (b i).gcd (d i)
  have hz : 0 < z := Nat.gcd_pos_of_pos_left _ ((h.apos i).trans (h.proper i))
  have hb : z ∣ b i := Nat.gcd_dvd_left _ _
  have hd : z ∣ d i := Nat.gcd_dvd_right _ _
  have hr : z ∣ g i * a (i+1) := by
    apply (Nat.dvd_add_iff_right hb).mpr
    rw [← (h.step i).eq]
    exact dvd_mul_of_dvd_right hd _
  have he : z ∣ g i * b (i+1) := by rw [← (h.step i).eq']; exact dvd_mul_of_dvd_left hb _
  have hg : z ∣ g i := by
    have hh := Nat.dvd_gcd hr he
    rwa [Nat.gcd_mul_left, (h.step i).ce.gcd_eq_one, mul_one] at hh
  apply (Nat.mul_dvd_mul_iff_left hz).mp
  rw [show z * (b i).lcm (d i) = b i * d i from Nat.gcd_mul_lcm _ _, (h.step i).eq']
  rw [mul_comm z, mul_comm (g i)]
  exact Nat.mul_dvd_mul_left _ hg

private lemma cost_bound (h : Trace a b d g) {n : ℕ} (hn : 0 < n) :
    (∏ i ∈ Finset.range n, g i) * a n < 2^n * a 0 := by
  have he (j : ℕ) : (∏ i ∈ Finset.range j, g i) = cost g j := by
    induction j with
    | zero => simp [cost]
    | succ j ih => rw [Finset.prod_range_succ,ih,cost]
  have ht (j : ℕ) : T a g j ≤ 2^j * a 0 := by
    induction j with
    | zero => simp [T,cost]
    | succ j ih =>
      rw [pow_succ]
      nlinarith only [h.tlt j,ih]
  rw [he]
  cases n with
  | zero => omega
  | succ j =>
    change T a g (j+1) < _
    rw [pow_succ]
    nlinarith only [h.tlt j,ht j]

theorem weighted (h : Trace a b d g) {n L : ℕ} (hn : 0 < n) (hL : 0 < L) :
    2 * (cap L (b 0) * ∏ i ∈ Finset.range n, cap L (d i)) <
      2^n * a 0 * cap L (b n) := by
  have hb (i : ℕ) := ((h.apos i).trans (h.proper i)).ne'
  have hd (i : ℕ) : d i ≠ 0 := by have := h.dlarge i; omega
  have hp := prefix_budget n hL hb hd (fun i => (h.step i).eq') (lcm_step h)
  refine lt_of_le_of_lt (Nat.mul_le_mul (h.two n) hp) ?_
  rw [← mul_assoc, mul_comm (a n)]
  exact Nat.mul_lt_mul_of_pos_right (cost_bound h hn) (cap_pos hL)

lemma cap_three {u : ℕ} (ho : Odd u) : cap 3 u = 3 ^ u.primeFactors.card := by
  unfold cap
  conv_rhs => rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hop := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
  have h3 : 3 ≤ p := by omega
  have hn : 0 < u.factorization p := by
    apply Nat.pos_of_ne_zero
    exact Finsupp.mem_support_iff.mp (by simpa using hp)
  exact min_eq_right (h3.trans (Nat.le_self_pow (by omega) _))

def mass (d : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.range n, (d i).primeFactors.card

theorem support (h : Trace a b d g) {n : ℕ} (hn : 0 < n) :
    3 ^ mass d n < 2^n * a 0 * 3^(b n).primeFactors.card := by
  have w := weighted h hn (show 0 < 3 by decide)
  have hd (i : ℕ) : cap 3 (d i) = 3^(d i).primeFactors.card := cap_three (h.step i).on'
  rw [cap_three (h.step n).ob] at w
  simp only [hd,Finset.prod_pow_eq_pow_sum] at w
  have h0 : 0 < cap 3 (b 0) := cap_pos (by decide)
  unfold mass
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ h0) (lt_of_le_of_lt
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) w)


variable {x : ℚ} {m : ℕ}

/-- A single horizon and a single truncation level can certify the upstream conclusion. -/
theorem terminate_of_budget (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hm : 6 ≤ m)
    {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (test : 2^n * A x m 0 * cap L (B x m n) ≤
      2 * (cap L (B x m 0) * ∏ i ∈ Finset.range n, cap L (label x m i))) :
    greedyUnitFractionRem {i | Odd i} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨d,g,h⟩ := upstream hx ho bad hm
  rw [label_eq h] at test
  exact (weighted h hn hL).not_ge test

private lemma power_gain {Y X : ℕ} (h : Y < X) (n : ℕ) :
    Y^n * (Y+n) ≤ X^n * Y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : Y*(Y+(n+1)) ≤ (Y+n)*X := by
      nlinarith only [Nat.mul_le_mul_left (Y+n) (show Y+1 ≤ X by omega),Nat.zero_le n]
    rw [pow_succ,pow_succ]
    exact calc
      _ = Y^n * (Y*(Y+(n+1))) := by ring
      _ ≤ Y^n * ((Y+n)*X) := Nat.mul_le_mul_left _ he
      _ = Y^n * (Y+n)*X := by ring
      _ ≤ X^n * Y * X := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

/-- For every rational r/s above log base three of two, a prefix with
at least r/s excess prime occurrences per step has explicitly bounded length. -/
theorem cutoff (h : Trace a b d g) {r s C n : ℕ} (hs : 0 < s) (rate : 2^s < 3^r)
    (hn : 0 < n)
    (thin : r*n + s*(b n).primeFactors.card ≤ s*mass d n + C) :
    n < 2^s * (a 0)^s * 3^C := by
  have hx := Nat.pow_le_pow_right (show 0 < 3 by decide) thin
  have he := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (support h hn) hs.ne')
    (show 0 < 3^C by positivity)
  have hh : (3^r)^n < (2^s)^n * (a 0)^s * 3^C := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (3^(b n).primeFactors.card)^s by omega)
    calc
      _ = 3^(r*n + s*(b n).primeFactors.card) := by
        rw [pow_add, pow_mul, mul_comm s, pow_mul]
      _ ≤ 3^(s*mass d n + C) := hx
      _ = (3^mass d n)^s*3^C := by rw [pow_add,mul_comm s,pow_mul]
      _ < _ := he
      _ = _ := by rw [mul_pow,mul_pow,← pow_mul,mul_comm n,pow_mul]; ring
  have hu := lt_of_le_of_lt (power_gain rate n)
    (Nat.mul_lt_mul_of_pos_right hh (show 0 < 2^s by positivity))
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2^s)^n by omega)
  calc
    _ ≤ (2^s)^n * (2^s+n) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ < _ := hu
    _ = _ := by ring

/-- The test counts distinct prime factors separately for each label and once
for the terminal denominator. It puts no bound on individual numerators. -/
theorem terminate_of_support (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hm : 6 ≤ m)
    {r s C : ℕ} (hs : 0 < s) (rate : 2^s < 3^r)
    (test : ∀ N : ℕ, ∃ n ≥ N, 0 < A x m n →
      r*n + s*(B x m n).primeFactors.card ≤ s*mass (label x m) n + C) :
    greedyUnitFractionRem {i | Odd i} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨d,g,h⟩ := upstream hx ho bad hm
  rw [label_eq h] at test
  obtain ⟨n,hn,hd⟩ := test (2^s * (A x m 0)^s * 3^C + 1)
  have := cutoff h hs rate (show 0 < n by omega) (hd (h.apos n))
  omega

/-- In particular a tail of choices with at least two distinct prime divisors
cannot survive if the denominator has at most (4n+C)/3 distinct prime factors
at arbitrarily late indices n. -/
theorem terminate_of_two_primes (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hm : 6 ≤ m)
    {C : ℕ}
    (many : ∀ i, 0 < A x m (i+1) → 2 ≤ (label x m i).primeFactors.card)
    (thin : ∀ N : ℕ, ∃ n ≥ N, 3*(B x m n).primeFactors.card ≤ 4*n + C) :
    greedyUnitFractionRem {i | Odd i} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨d,g,h⟩ := upstream hx ho bad hm
  rw [label_eq h] at many
  obtain ⟨n,hn,hd⟩ := thin (2^3 * (A x m 0)^3 * 3^C + 1)
  have hm : 2*n ≤ mass d n := by
    have H := Finset.sum_le_sum (s := Finset.range n)
      (fun i _ => many i (h.apos (i+1)))
    simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm n 2, mass] using H
  have := cutoff h (r := 2) (s := 3) (C := C) (by decide) (by decide)
    (show 0 < n by omega) (by omega)
  omega

#print axioms weighted
#print axioms support
#print axioms cutoff
#print axioms terminate_of_budget
#print axioms terminate_of_support
#print axioms terminate_of_two_primes
end OddBudget
