import UpstreamSource
import UpstreamR2

/-!
# Excess prime support above a moving cutoff

For each label keep the primes at least Y and also every prime whose
valuation exceeds the full cancellation valuation. Large labels therefore
retain at least one prime even when they have no prime at least Y.
Only repeated or erased incidences above the cutoff can cost anything.
-/

open Filter Finset Erdos282
namespace OddGreedy.Source.Pincer

/-- The primes counted at one label with threshold Y and cancellation product C. -/
def keep (Y C D : ℕ) : Finset ℕ :=
  D.primeFactors.filter fun p => Y ≤ p ∨ C.factorization p < D.factorization p

/-- The contribution beyond one prime per label. -/
def extra (d : ℕ → ℕ) (n Y C : ℕ) : ℕ :=
  ∑ i ∈ range n, ((keep Y C (d i)).card - 1)

/-- Count labels having at least two distinct prime factors at least Y. -/
def split (d : ℕ → ℕ) (n Y : ℕ) : Finset ℕ :=
  (range n).filter fun i => 2 ≤ ((d i).primeFactors.filter (Y ≤ ·)).card

variable {a b d g : ℕ → ℕ} {n Y C D p i t : ℕ}

/-- A label with no counted factor divides the total cancellation. -/
theorem keep_pos (hC : 0 < C) (hd : C < D) (Y : ℕ) : 0 < (keep Y C D).card := by
  by_contra hn
  have hd' : D ≠ 0 := by omega
  have hdiv : D ∣ C := by
    apply (Nat.factorization_prime_le_iff_dvd hd' hC.ne').mp
    intro p hp
    by_contra! h
    have hv : p ∣ D := (hp.dvd_iff_one_le_factorization hd').mpr (by omega)
    exact hn (card_pos.mpr ⟨p,mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hv,hd'⟩,Or.inr h⟩⟩)
  exact hd.not_ge (Nat.le_of_dvd hC hdiv)

theorem keep_of_coprime (hc : D.Coprime C) (Y : ℕ) :
    keep Y C D = D.primeFactors := by
  apply filter_true_of_mem
  intro p hp
  right
  have ht := disjoint_left.mp hc.disjoint_primeFactors hp
  rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at ht
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  omega

private theorem at_prime (h : Prefix a b d g n) (hp : p.Prime) (Y : ℕ) :
    ((range n).filter fun i => p ∈ keep Y (cost g n) (d i)).card ≤
      (if p ∈ (b n).primeFactors then 1 else 0) +
      (if Y ≤ p then (cost g n).factorization p else 0) := by
  let I := (range n).filter fun i => p ∈ keep Y (cost g n) (d i)
  have sub : I ⊆ occurrences d n p := by
    intro i hi
    obtain ⟨hr,hm⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hr,(mem_filter.mp hm).1⟩
  change I.card ≤ _
  by_cases hy : Y ≤ p
  · rw [if_pos hy]
    by_cases hb : p ∈ (b n).primeFactors
    · rw [if_pos hb,add_comm]
      exact (card_le_card sub).trans (h.multiplicity hp)
    rw [if_neg hb,zero_add]
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hb
    have hv := h.val_balance p
    have hi : I.card ≤ ∑ j ∈ I, (d j).factorization p := by
      rw [card_eq_sum_ones]
      apply sum_le_sum
      intro j hj
      obtain ⟨hr,hm⟩ := mem_filter.mp (sub hj)
      exact (hp.dvd_iff_one_le_factorization (h.dpos _ (mem_range.mp hr)).ne').mp
        (Nat.dvd_of_mem_primeFactors hm)
    have hs := sum_le_sum_of_subset (f := fun j => (d j).factorization p)
      (show I ⊆ range n from filter_subset _ _)
    omega
  · rw [if_neg hy,add_zero]
    have single (j) (hj : j ∈ I) : Sole b d g n j p := by
      obtain ⟨hr,hm⟩ := mem_filter.mp hj
      exact h.sole_of_large_power (mem_range.mp hr) ((mem_filter.mp hm).2.resolve_left hy)
    rcases I.eq_empty_or_nonempty with he|⟨j,hj⟩
    · simp [he]
    have sj := single j hj
    rw [if_pos sj.1]
    have hs : I ⊆ {j} := by
      intro k hk
      apply mem_singleton.mpr
      by_contra hn
      have hlt := sj.unique (mem_range.mp (mem_filter.mp hk).1) hn
      rw [(single k hk).2.2.1] at hlt
      exact lt_irrefl _ hlt
    simpa using card_le_card hs

/-- The threshold can be chosen separately at every horizon. -/
theorem total (h : Prefix a b d g n) (hy : 1 < Y) :
    ∑ i ∈ range n, (keep Y (cost g n) (d i)).card ≤
      (b n).primeFactors.card + Nat.log Y (cost g n) := by
  let F := fun i => keep Y (cost g n) (d i)
  let S := (range n).biUnion F
  have count (i) (hi : i ∈ range n) :
      (F i).card = ∑ p ∈ S, if p ∈ F i then 1 else 0 :=
    card_eq_sum_ite (fun p hp => mem_biUnion.mpr ⟨i,hi,hp⟩)
  have hit (p) (hp : p ∈ S) : (∑ i ∈ range n, if p ∈ F i then 1 else 0) ≤
      (if p ∈ (b n).primeFactors then 1 else 0) +
      (if Y ≤ p then (cost g n).factorization p else 0) := by
    obtain ⟨i,_,hm⟩ := mem_biUnion.mp hp
    have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hm).1
    simpa only [sum_boole,Nat.cast_id,F] using at_prime h hpr Y
  change ∑ i ∈ range n, (F i).card ≤ _
  rw [sum_congr rfl count,sum_comm]
  apply le_trans (sum_le_sum hit)
  rw [sum_add_distrib]
  apply Nat.add_le_add
  · rw [sum_ite_mem,sum_const,smul_eq_mul,mul_one]
    exact card_le_card inter_subset_right
  · rw [← sum_filter]
    apply Nat.le_log_of_pow_le hy
    rw [← prod_pow_eq_pow_sum]
    refine le_trans ?_ (part_le (S.filter (Y ≤ ·)) h.cost_pos.ne')
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    exact Nat.pow_le_pow_left (mem_filter.mp hp).2 _

/-- The central finite inequality. At most t+1 labels lack a counted prime. -/
theorem bound (h : Prefix a b d g n) (hd : 5 ≤ d 0) (hy : 1 < Y)
    (ht : cost g n ≤ 2^(2^t)) :
    n + extra d n Y (cost g n) ≤
      (b n).primeFactors.card + Nat.log Y (cost g n) + (t+1) := by
  let F := fun i => keep Y (cost g n) (d i)
  have per (i) (hi : i ∈ range n) : 1 + ((F i).card - 1) ≤
      (F i).card + (if i ∈ range (t+1) then 1 else 0) := by
    split
    · omega
    · next hn =>
      have hh : t < i := by have := mem_range.mp hi; simp at hn; omega
      have hg := h.label_growth (i := i-1) hd (by have := mem_range.mp hi; omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hg
      have hv : 2^(2^t) ≤ (2:ℕ)^(2^(i-1)) :=
        Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
      have hc := h.cost_pos
      have hp : 0 < (F i).card := keep_pos hc (show cost g n < d i by omega) Y
      omega
  have hs := sum_le_sum per
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_range,
    sum_ite_mem,sum_const,smul_eq_mul,mul_one] at hs
  have ht' : ((range n) ∩ range (t+1)).card ≤ t+1 := by
    simp
  exact hs.trans (Nat.add_le_add (total h hy) ht')

/-- A bonus at every label that is coprime to the cancellation product,
including labels containing small primes. -/
theorem coprime_bonus (h : Prefix a b d g n) (hd : 5 ≤ d 0)
    (ht : cost g n ≤ 2^(2^t)) (I : Finset ℕ) (hi : I ⊆ range n)
    (hc : ∀ i ∈ I, (d i).Coprime (cost g n)) :
    n + ∑ i ∈ I, ((d i).primeFactors.card - 1) ≤ (b n).primeFactors.card + (t+1) := by
  let Y := cost g n + 1
  have hy : 1 < Y := by unfold Y; have := h.cost_pos; omega
  have hb := bound h hd hy ht
  rw [Nat.log_of_lt (show cost g n < Y by unfold Y; omega),add_zero] at hb
  apply le_trans _ hb
  apply Nat.add_le_add_left
  apply le_trans _ (sum_le_sum_of_subset (f := fun i => (keep Y (cost g n) (d i)).card - 1) hi)
  exact sum_le_sum (fun i hm => by rw [keep_of_coprime (hc i hm)])

theorem split_le_extra (d : ℕ → ℕ) (n Y C : ℕ) :
    (split d n Y).card ≤ extra d n Y C := by
  unfold split
  rw [card_eq_sum_ones]
  apply le_trans _ (sum_le_sum_of_subset (f := fun i => (keep Y C (d i)).card - 1)
    (show split d n Y ⊆ range n from filter_subset _ _))
  apply sum_le_sum
  intro i hi
  have hsub : (d i).primeFactors.filter (Y ≤ ·) ⊆ keep Y C (d i) := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,Or.inl (mem_filter.mp hp).2⟩
  have := (mem_filter.mp hi).2.trans (card_le_card hsub)
  omega

/-- A bound with no cancellation information in its statement. -/
theorem splits (h : Prefix a b d g n) (hd : 5 ≤ d 0) (hy : 1 < Y)
    (ht : n + a 0 ≤ 2^t) :
    n + (split d n Y).card ≤
      (b n).primeFactors.card + Nat.log Y (2^n * a 0) + (t+1) := by
  have hc : cost g n ≤ 2^(2^t) := calc
    _ ≤ 2^n * a 0 := h.cost_le
    _ ≤ 2^n * 2^(a 0) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2^(n + a 0) := (pow_add _ _ _).symm
    _ ≤ 2^(2^t) := Nat.pow_le_pow_right (by decide) ht
  exact le_trans (Nat.add_le_add_left (split_le_extra d n Y (cost g n)) _)
    ((bound h hd hy hc).trans (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.log_mono_right h.cost_le) _) _))


/-- At the upstream offset eight, labels are read from consecutive remainders. -/
noncomputable def labels (x : ℚ) := OddProjective.label x 8

/-- The cancellation product computed from the observed prefix. -/
noncomputable def cancelled (x : ℚ) (n : ℕ) : ℕ :=
  B x 0 * (∏ i ∈ range n, labels x i) / B x n

variable {x : ℚ}

theorem actual (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0)) :
    ∃ g : ℕ → ℕ, 5 ≤ labels x 0 ∧
      (∀ n, Prefix (A x) (B x) (labels x) g n) ∧ ∀ n, cancelled x n = cost g n := by
  obtain ⟨d,g,h₀,_,h⟩ := prefixes hx ho bad
  have he : labels x = d := by
    funext i
    have e := h (i+1)
    have p : 0 < (B x i : ℚ) := by exact_mod_cast e.bpos i (by omega)
    have p' : 0 < (B x (i+1) : ℚ) := by exact_mod_cast e.bpos _ le_rfl
    have hp : 0 < (d i : ℚ) := by exact_mod_cast e.dpos i (by omega)
    have ht : (A x i : ℚ)*d i = B x i + g i*(A x (i+1) : ℚ) := by
      exact_mod_cast e.num i (by omega)
    have hb : (B x i : ℚ)*d i = g i*(B x (i+1) : ℚ) := by
      exact_mod_cast e.den i (by omega)
    have eq : (A x i : ℚ)/B x i - A x (i+1)/(B x (i+1) : ℚ) = (d i : ℚ)⁻¹ := by
      rw [div_sub_div _ _ p.ne' p'.ne', ← one_div,
        div_eq_div_iff (mul_ne_zero p.ne' p'.ne') hp.ne']
      linear_combination (B x (i+1) : ℚ)*ht - (A x (i+1) : ℚ)*hb
    change ((A x i : ℚ)/B x i - A x (i+1)/(B x (i+1) : ℚ)).den = d i
    rw [eq,Rat.den_inv_of_ne_zero hp.ne']
    simp
  refine ⟨g,by rw [he]; exact h₀,?_,?_⟩
  · rw [he]
    exact h
  · intro n
    rw [cancelled,he,← (h n).balance,Nat.mul_div_cancel_left _ ((h n).bpos n le_rfl)]

theorem terminate_of_extra (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (hy : 1 < Y) (ht : cancelled x n ≤ 2^(2^t))
    (test : (B x n).primeFactors.card + Nat.log Y (cancelled x n) + (t+1) <
      n + extra (labels x) n Y (cancelled x n)) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨g,h₀,h,hc⟩ := actual hx ho bad
  rw [hc] at ht test
  exact test.not_ge (bound (h n) h₀ hy ht)

theorem terminate_of_splits (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (hy : 1 < Y) (ht : n + A x 0 ≤ 2^t)
    (test : (B x n).primeFactors.card + Nat.log Y (2^n * A x 0) + (t+1) <
      n + (split (labels x) n Y).card) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨g,h₀,h,_⟩ := actual hx ho bad
  exact test.not_ge (splits (h n) h₀ hy ht)

/-- A dyadic lower bound on the cutoff makes the loss quantitative. -/
theorem log_bound {k u : ℕ} (hy : 2^k ≤ Y) (hu : 0 < u) :
    k * Nat.log Y (2^n * u) ≤ n + u := by
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  rw [pow_mul]
  exact (Nat.pow_le_pow_left hy _).trans ((Nat.pow_log_le_self _ (by positivity)).trans
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le))

/-- A finite estimate for the two additive losses. -/
theorem small_error (k u : ℕ) (hu : 0 < u) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ t : ℕ, n + u ≤ 2^t ∧
      k * (Nat.log (2^(2*k+1)) (2^n * u) + (t+1)) ≤ n := by
  let m := 8*k + 2*u + 10
  refine ⟨2^m,fun n hn => ?_⟩
  let t := Nat.log 2 (n+u) + 1
  have hm : m ≤ Nat.log 2 (n+u) :=
    Nat.le_log_of_pow_le (by decide) (hn.trans (Nat.le_add_right _ _))
  refine ⟨t,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+u)).le,?_⟩
  have hs : (Nat.log 2 (n+u))^2 ≤ n+u :=
    (square_le_pow (by unfold m at hm; omega)).trans (Nat.pow_log_le_self _ (by omega))
  have hl := log_bound (n := n) (k := 2*k+1) le_rfl hu
  have hbig : 8*k + 2*u + 10 ≤ Nat.log 2 (n+u) := hm
  unfold t
  nlinarith only [hs,hl,hbig,Nat.mul_le_mul_right (Nat.log 2 (n+u)) hbig,
    Nat.zero_le (Nat.log (2^(2*k+1)) (2^n * u)),Nat.zero_le (u * Nat.log 2 (n+u)),
    Nat.zero_le k,Nat.zero_le (Nat.log 2 (n+u))]

/-- A positive density of labels with two large prime factors forces excess
denominator support. No restriction is made on the other labels. -/
theorem terminate_of_rate (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (k : ℕ)
    (test : ∀ N : ℕ, ∃ n ≥ N, k * (B x n).primeFactors.card + n <
      k * (n + (split (labels x) n (2^(2*k+1))).card)) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨g,h₀,h,_⟩ := actual hx ho bad
  obtain ⟨N,hN⟩ := small_error k _ ((h 0).apos 0 le_rfl)
  obtain ⟨n,hn,ht⟩ := test N
  obtain ⟨t,ht',he⟩ := hN n hn
  have hy : 1 < (2:ℕ)^(2*k+1) := one_lt_pow₀ (by decide) (by omega)
  have hb := Nat.mul_le_mul_left k (splits (h n) h₀ hy ht')
  rw [add_assoc,mul_add k (B x n).primeFactors.card] at hb
  omega

end OddGreedy.Source.Pincer

#print axioms OddGreedy.Source.Pincer.total
#print axioms OddGreedy.Source.Pincer.bound
#print axioms OddGreedy.Source.Pincer.coprime_bonus
#print axioms OddGreedy.Source.Pincer.splits
#print axioms OddGreedy.Source.Pincer.actual
#print axioms OddGreedy.Source.Pincer.terminate_of_extra
#print axioms OddGreedy.Source.Pincer.terminate_of_splits
#print axioms OddGreedy.Source.Pincer.terminate_of_rate
