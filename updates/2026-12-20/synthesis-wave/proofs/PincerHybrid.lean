import PincerWindow

/-!
# Combining the window test with the large-prime count

A failing two-step transition can be paid for by any positive number K
of extra primes among its two labels. The cutoff Y may depend on the cut.
The criterion includes arbitrary earlier behavior and has no numerator ceiling.
-/

open OddGreedy.R3 Filter Erdos282 Finset
namespace OddGreedy.Source.Pincer

/-- With D = 2 there is no rise restriction. D = 1 uses the mixed rise bound. -/
def Growth (u : ℕ → ℕ) (D s n : ℕ) : Prop :=
  D = 2 ∨ D = 1 ∧ ∀ j, s ≤ j → j < n → Rise (u j) (u (j+1))

/-- Each failed window starting at an odd numerator must have at least K
units available on its two edges together. -/
def Cover (u w : ℕ → ℕ) (K s n : ℕ) : Prop :=
  ∀ j, s ≤ j → j+2 ≤ n → Odd (u j) → w j + w (j+1) < K →
    Pass (u j) (u (j+1)) (u (j+2))

def overhead (u : ℕ → ℕ) (s : ℕ) := s + 6*(rank (u s)+rank (u (s+1))) + 20

/-- Cost of an exception when counting single edges. -/
def lengthCost (D : ℕ) := 2*(10+3*D)

/-- Extra prime factors at least Y, after reserving one per label. -/
def largeBonus (d : ℕ → ℕ) (Y i : ℕ) :=
  ((d i).primeFactors.filter (Y ≤ ·)).card - 1

variable {u v d g w : ℕ → ℕ} {D K s n Y C t : ℕ} {x : ℚ}

theorem Chain.covered (h : Chain u v d g)
    (hk : 0 < K) (hs : s ≤ n) (hg : Growth u D s n) (hc : Cover u w K s n) :
    K*n ≤ lengthCost D * (∑ i ∈ range n, w i) + K * overhead u s := by
  let a := fun j => u (s+j)
  have tail : Chain a (fun j => v (s+j)) (fun j => d (s+j)) (fun j => g (s+j)) :=
    ⟨fun j => h.lo _, fun j => h.step _⟩
  let W := fun k => ∑ j ∈ range k, w j
  let F := fun j => W (s+j) / K
  have hm : Monotone F := fun _ _ hij =>
    Nat.div_le_div_right (sum_le_sum_of_subset (range_mono (Nat.add_le_add_left hij s)))
  have wide (j) (hj : j+2 ≤ n-s) (_ : Odd (a j)) :
      rank (a (j+2)) ≤ rank (a j) + D := by
    rcases hg with rfl|⟨rfl,r⟩
    · exact tail.up_two j
    · exact Chain.up_one (r (s+j) (by omega) (by omega))
        (r (s+j+1) (by omega) (by omega))
  have free (j) (hj : j+2 ≤ n-s) (ho : Odd (a j)) (he : F (j+2) = F j) :
      Pass (a j) (a (j+1)) (a (j+2)) := by
    apply hc (s+j) (by omega) (by omega) ho
    by_contra! hn
    have hw : W (s+j) + K ≤ W (s+(j+2)) := by
      rw [show s+(j+2) = s+j+1+1 by omega]
      unfold W
      rw [sum_range_succ,sum_range_succ]
      omega
    have ht := Nat.div_le_div_right (c := K) hw
    rw [Nat.add_div_right _ hk] at ht
    unfold F at he
    omega
  have hb := tail.full_count F hm (n-s) wide free
  change n-s ≤ lengthCost D * (W (s+(n-s)) / K) + 6*(rank (u s)+rank (u (s+1))) + 20 at hb
  rw [Nat.add_sub_of_le hs] at hb
  have hh : n ≤ lengthCost D * (W n / K) + overhead u s := by
    unfold overhead
    omega
  have cost := Nat.mul_le_mul_left (lengthCost D) (Nat.mul_div_le (W n) K)
  exact le_trans (Nat.mul_le_mul_left K hh) (by
    rw [mul_add,mul_left_comm K]
    exact Nat.add_le_add_right cost _)

lemma bonus_le (d : ℕ → ℕ) (Y C i : ℕ) :
    largeBonus d Y i ≤ (keep Y C (d i)).card - 1 := by
  refine Nat.sub_le_sub_right (card_le_card ?_) _
  intro p hp
  exact mem_filter.mpr ⟨(mem_filter.mp hp).1,Or.inl (mem_filter.mp hp).2⟩

/-- Single-cut test with the full valuation-sensitive bonus and observed cost. -/
theorem terminate_of_hybrid (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (hk : 0 < K) (hs : s ≤ n) (hy : 1 < Y) (ht : cancelled x n ≤ 2^(2^t))
    (hg : Growth (A x) D s n)
    (hc : Cover (A x) (fun i => (keep Y (cancelled x n) (labels x i)).card - 1) K s n)
    (thin : lengthCost D * ((B x n).primeFactors.card + Nat.log Y (cancelled x n) + (t+1)) +
      K * overhead (A x) s < (lengthCost D + K) * n) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨d,g,h⟩ := chain_of_failure hx ho bad
  have hb := h.covered hk hs hg hc
  have ht' : n + extra (labels x) n Y (cancelled x n) ≤
      (B x n).primeFactors.card + Nat.log Y (cancelled x n) + (t+1) :=
    le_of_not_gt fun he => bad (terminate_of_extra hx ho hy ht he)
  have hh := Nat.mul_le_mul_left (lengthCost D) ht'
  rw [mul_add] at hh
  rw [add_mul] at thin
  unfold extra at hh
  omega

/-- A single-cut test using only the observed labels and numerators and the
initial and final states. -/
theorem terminate_of_large_windows (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (hk : 0 < K) (hs : s ≤ n) (hy : 1 < Y) (ht : n + A x 0 ≤ 2^t)
    (hg : Growth (A x) D s n) (hc : Cover (A x) (largeBonus (labels x) Y) K s n)
    (thin : lengthCost D * ((B x n).primeFactors.card + Nat.log Y (2^n * A x 0) + (t+1)) +
      K * overhead (A x) s < (lengthCost D + K) * n) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨g,_,h,hC⟩ := actual hx ho bad
  have hl : cancelled x n ≤ 2^n * A x 0 := by rw [hC]; exact (h n).cost_le
  have hbig : cancelled x n ≤ 2^(2^t) := calc
    _ ≤ 2^n * A x 0 := hl
    _ ≤ 2^n * 2^(A x 0) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2^(n + A x 0) := (pow_add _ _ _).symm
    _ ≤ 2^(2^t) := Nat.pow_le_pow_right (by decide) ht
  apply bad
  apply terminate_of_hybrid hx ho hk hs hy hbig hg
  · intro i hi hn ho' he
    exact hc i hi hn ho' (lt_of_le_of_lt (Nat.add_le_add (bonus_le _ _ _ _) (bonus_le _ _ _ _)) he)
  · exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.log_mono_right hl) _) _)) _) thin


private lemma margin {L K a b k n h e z C : ℕ}
    (gap : L*(k*a+b) < K*k*b) (big : k*(L*C+b*K*h) < n)
    (thin : b*z ≤ (a+b)*n+C) (err : k*e ≤ n) :
    L*(z+e)+K*h < (L+K)*n := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ b*k by omega)
  have h1 := Nat.mul_le_mul_left (k*L) thin
  have h2 := Nat.mul_le_mul_left (L*b) err
  have h3 := Nat.mul_le_mul_right n (show L*(k*a+b)+1 ≤ K*k*b by omega)
  linarith only [h1,h2,h3,big]

/-- If the denominator support is at most (1+a/b)n + O(1) along a sequence
of cuts, any K with K / lengthCost D > a/b + 1/k suffices. -/
theorem terminate_of_hybrid_rate (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    {a b k : ℕ} (gap : lengthCost D * (k*a+b) < K*k*b)
    (test : ∀ N : ℕ, ∃ n ≥ N, Growth (A x) D s n ∧
      Cover (A x) (largeBonus (labels x) (2^(2*k+1))) K s n ∧
      b * (B x n).primeFactors.card ≤ (a+b)*n+C) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨g,_,h,_⟩ := actual hx ho bad
  obtain ⟨N,hN⟩ := small_error k _ ((h 0).apos 0 le_rfl)
  let bound := k * (lengthCost D * C + b*K*overhead (A x) s)
  obtain ⟨m,hm,hg,hc,ht⟩ := test (N+s+bound+1)
  obtain ⟨t,ht',he⟩ := hN m (by omega)
  have hy : 1 < (2:ℕ)^(2*k+1) := one_lt_pow₀ (by decide) (by omega)
  have hk : 0 < K := Nat.pos_of_ne_zero (by intro hh; simp [hh] at gap)
  apply bad
  apply terminate_of_large_windows hx ho hk (by omega) hy ht' hg hc
  rw [add_assoc (B x m).primeFactors.card]
  exact margin gap (show bound < m by omega) ht he

/-- An explicit version at the 4/3 support threshold, with no rise restriction.
On every failing pair require eleven extra large prime factors in total.
All passing pairs can consist of arbitrary labels. -/
theorem terminate_four_thirds (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (test : ∀ N : ℕ, ∃ n ≥ N, Cover (A x) (largeBonus (labels x) (2^195)) 11 s n ∧
      3 * (B x n).primeFactors.card ≤ 4*n+C) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  apply terminate_of_hybrid_rate hx ho (s := s) (k := 97) (D := 2) (K := 11)
    (a := 1) (b := 3) (C := C) (by decide)
  intro N
  obtain ⟨n,hn,hc,ht⟩ := test N
  exact ⟨n,hn,Or.inl rfl,hc,ht⟩

end OddGreedy.Source.Pincer

#print axioms OddGreedy.Source.Pincer.Chain.covered
#print axioms OddGreedy.Source.Pincer.terminate_of_hybrid
#print axioms OddGreedy.Source.Pincer.terminate_of_large_windows
#print axioms OddGreedy.Source.Pincer.terminate_of_hybrid_rate
#print axioms OddGreedy.Source.Pincer.terminate_four_thirds
