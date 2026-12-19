import Source

/-!
# Aggregate cancellation bounds, including a bound for full labels

At each prime the reduced denominator gets its power from a single source.
After deleting at most one label per supported prime at the cut, the
product of the remaining supported parts divides the corresponding cost.
The support can include every prime of the cost, testing privacy of entire
labels in a finite trajectory.
-/

namespace OddGreedy.Source

open Finset

variable {a b d g : ℕ → ℕ} {n p i : ℕ} {S T I : Finset ℕ}

theorem part_dvd_of_subset (h : T ⊆ S) (x : ℕ) : part T x ∣ part S x :=
  prod_dvd_prod_of_subset T S _ h

theorem Prefix.val_balance (h : Prefix a b d g n) (p : ℕ) :
    (b n).factorization p + (cost g n).factorization p =
    (b 0).factorization p + ∑ j ∈ range n, (d j).factorization p := by
  have eq := congrArg (fun x => x.factorization p) h.balance
  have hd : ∀ j ∈ range n, d j ≠ 0 := fun j hj => (h.dpos _ (mem_range.mp hj)).ne'
  simpa only [Nat.factorization_mul (h.bpos _ le_rfl).ne' h.cost_pos.ne',
    Nat.factorization_mul (h.bpos _ (Nat.zero_le n)).ne' (prod_ne_zero_iff.mpr hd),
    Finsupp.add_apply, Nat.factorization_prod_apply hd] using eq

/-- An index equal to n denotes the initial denominator. -/
theorem Prefix.choose_source (h : Prefix a b d g n) (hp : p.Prime) :
    ∃ k : ℕ, ∀ I ⊆ range n, k ∉ I →
      ∑ j ∈ I, (d j).factorization p ≤ (cost g n).factorization p := by
  have hb := h.val_balance p
  rcases h.envelope hp with h₀ | ⟨k,hk,hk'⟩
  · refine ⟨n, fun I hI _ => ?_⟩
    have := sum_le_sum_of_subset (f := fun j => (d j).factorization p) hI
    omega
  · refine ⟨k, fun I hI hki => ?_⟩
    have sub : I ⊆ (range n).erase k := by
      intro j hj
      exact mem_erase.mpr ⟨by rintro rfl; contradiction, hI hj⟩
    have := sum_le_sum_of_subset (f := fun j => (d j).factorization p) sub
    rw [← add_sum_erase _ _ (mem_range.mpr hk)] at hb
    omega

/-- Retain any subset avoiding the deleted indices. Even the product over
index-dependent supports divides the supported part of the total cost. -/
theorem Prefix.aggregate (h : Prefix a b d g n) (S : Finset ℕ) :
    ∃ E : Finset ℕ, E ⊆ range n ∧ E.card ≤ (S ∩ (b n).primeFactors).card ∧
      ∀ I ⊆ range n, Disjoint I E → ∀ W : ℕ → Finset ℕ, (∀ i ∈ I, W i ⊆ S) →
        (∏ j ∈ I, part (W j) (d j)) ∣ part S (cost g n) := by
  let K := S ∩ (b n).primeFactors
  have sel : ∀ p ∈ K, ∃ k : ℕ, ∀ I ⊆ range n, k ∉ I →
      ∑ j ∈ I, (d j).factorization p ≤ (cost g n).factorization p :=
    fun p hp => h.choose_source (Nat.mem_primeFactors.mp (mem_inter.mp hp).2).1
  choose! f hf using sel
  let E := K.image f ∩ range n
  refine ⟨E, inter_subset_right, (card_le_card inter_subset_left).trans card_image_le, ?_⟩
  intro I hI dis W hW
  refine dvd_trans (prod_dvd_prod_of_dvd _ (fun j => part S (d j))
    (fun j hj => part_dvd_of_subset (hW j hj) _)) ?_
  unfold part
  rw [prod_comm]
  apply prod_dvd_prod_of_dvd
  intro p hp
  rw [Finset.prod_pow_eq_pow_sum]
  apply Nat.pow_dvd_pow
  by_cases hk : p ∈ K
  · refine hf p hk I hI ?_
    intro hm
    exact disjoint_left.mp dis hm (mem_inter.mpr ⟨mem_image_of_mem _ hk, hI hm⟩)
  · have hz : (b n).factorization p = 0 := by
      by_contra hn
      apply hk
      refine mem_inter.mpr ⟨hp, ?_⟩
      rw [← Nat.support_factorization]
      exact Finsupp.mem_support_iff.mpr hn
    have hb := h.val_balance p
    have := sum_le_sum_of_subset (f := fun j => (d j).factorization p) hI
    omega

/-- Count at a threshold U unrelated to the cut or label sizes. -/
theorem Prefix.aggregate_count (h : Prefix a b d g n) (S : Finset ℕ) {U : ℕ} (hu : 1 < U)
    {W : ℕ → Finset ℕ} (hw : ∀ i ∈ I, W i ⊆ S)
    (hi : I ⊆ range n) (ht : ∀ i ∈ I, U ≤ part (W i) (d i)) :
    I.card ≤ (S ∩ (b n).primeFactors).card + Nat.log U (cost g n) := by
  obtain ⟨E, _, he, hd⟩ := h.aggregate S
  have hv := hd (I \ E) (sdiff_subset.trans hi) sdiff_disjoint W
    (fun i hm => hw i (mem_sdiff.mp hm).1)
  have hl : U ^ (I \ E).card ≤ cost g n := by
    apply le_trans _ (part_le S h.cost_pos.ne')
    refine le_trans ?_ (Nat.le_of_dvd (part_pos _ _) hv)
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    exact fun i hm => ht i (mem_sdiff.mp hm).1
  have := Nat.le_log_of_pow_le hu hl
  have := le_card_sdiff E I
  omega


theorem Prefix.cancel_sq (h : Prefix a b d g n) (hi : i < n) : g i ∣ d i ^ 2 := by
  have hd : g i ∣ b i * d i := by rw [h.den i hi]; exact dvd_mul_right _ _
  have h₁ : g i ∣ a i * d i ^ 2 := by
    rw [sq, ← mul_assoc, h.num i hi, add_mul]
    exact dvd_add hd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have h₂ : g i ∣ b i * d i ^ 2 := by
    rw [sq, ← mul_assoc]
    exact dvd_mul_of_dvd_left hd _
  have h₃ := Nat.dvd_gcd h₁ h₂
  rwa [Nat.gcd_mul_right, (h.red _ hi.le).gcd_eq_one, one_mul] at h₃

/-- If a label has no prime in the cost, all of it survives, no other
source contains any of its primes, and its own step is cancellation free. -/
theorem Prefix.whole_label (h : Prefix a b d g n) (hi : i < n)
    (hc : ∀ p ∈ (d i).primeFactors, p ∉ (cost g n).primeFactors) :
    g i = 1 ∧ ∀ p ∈ (d i).primeFactors,
      (b n).factorization p = (d i).factorization p ∧
      ¬p ∣ b 0 ∧ ∀ j < n, j ≠ i → ¬p ∣ d j := by
  constructor
  · by_contra hne
    obtain ⟨p,hp,hg⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hne
    have hd := hp.dvd_of_dvd_pow (hg.trans (h.cancel_sq hi))
    exact hc p (Nat.mem_primeFactors.mpr ⟨hp, hd, (h.dpos _ hi).ne'⟩)
      (Nat.mem_primeFactors.mpr ⟨hp, hg.trans (dvd_prod_of_mem g (mem_range.mpr hi)),
        h.cost_pos.ne'⟩)
  intro p hp
  obtain ⟨hp',hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have hz := hc p hp
  rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hz
  have hv := (hp'.dvd_iff_one_le_factorization hn).mp hd
  obtain ⟨_,_,he,hs⟩ := h.sole_of_large_power hi (show
    (cost g n).factorization p < (d i).factorization p by omega)
  refine ⟨he, fun hm => ?_, fun j hj hji hm => ?_⟩
  · have := (hp'.dvd_iff_one_le_factorization (h.bpos _ (Nat.zero_le n)).ne').mp hm
    omega
  · have := (hp'.dvd_iff_one_le_factorization (h.dpos _ hj).ne').mp hm
    have hl := single_le_sum (f := fun j => (d j).factorization p)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hji, mem_range.mpr hj⟩)
    omega

/-- The indices of occurrences, counting a label once at a given prime. -/
def occurrences (d : ℕ → ℕ) (n p : ℕ) : Finset ℕ :=
  (range n).filter fun j => p ∈ (d j).primeFactors

theorem Prefix.multiplicity (h : Prefix a b d g n) (hp : p.Prime) :
    (occurrences d n p).card ≤ (cost g n).factorization p + 1 := by
  obtain ⟨k,hk⟩ := h.choose_source hp
  let I := occurrences d n p
  have hs : I ⊆ range n := filter_subset _ _
  have hl := hk (I.erase k) ((erase_subset _ _).trans hs) (notMem_erase _ _)
  have hi : (I.erase k).card ≤ ∑ j ∈ I.erase k, (d j).factorization p := by
    rw [Finset.card_eq_sum_ones]
    apply sum_le_sum
    intro j hj
    obtain ⟨hr,hp'⟩ := mem_filter.mp (mem_of_mem_erase hj : j ∈ occurrences d n p)
    exact (hp.dvd_iff_one_le_factorization (h.dpos _ (mem_range.mp hr)).ne').mp
      (Nat.dvd_of_mem_primeFactors hp')
  change I.card ≤ _
  by_cases ht : k ∈ I
  · have := card_erase_add_one ht
    omega
  · rw [erase_eq_of_notMem ht] at hi hl
    omega


/-- One factor 3 for each hit. A cost prime at least 9 pays even for
its first hit, because 3^(e+1) is at most p^e when e is positive. -/
theorem Prefix.charge_hits (h : Prefix a b d g n) (odd : ∀ j < n, Odd (d j))
    (hs : ∀ q, q.Prime → 3 ≤ q → q < 9 → q ∈ S)
    (hp : p ∈ S ∪ (cost g n).primeFactors) :
    3 ^ (occurrences d n p).card ≤ (if p ∈ S then 3 else 1) * p ^ (cost g n).factorization p := by
  by_cases hne : (occurrences d n p).Nonempty
  · obtain ⟨j,hj⟩ := hne
    obtain ⟨ht,hd⟩ := mem_filter.mp hj
    obtain ⟨hq,hdiv,_⟩ := Nat.mem_primeFactors.mp hd
    have h3 : 3 ≤ p := by
      have h2 := hq.two_le
      have hv := Nat.odd_iff.mp (odd j (mem_range.mp ht))
      have hnot : p ≠ 2 := by
        rintro rfl
        have := Nat.mod_eq_zero_of_dvd hdiv
        omega
      omega
    have hle := h.multiplicity hq
    split
    · apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) hle)
      rw [pow_succ', Nat.mul_le_mul_left_iff (by decide : 0 < 3)]
      exact Nat.pow_le_pow_left h3 _
    · rename_i hn
      have hb : 9 ≤ p := by by_contra! hl; exact hn (hs p hq h3 hl)
      have hm := (mem_union.mp hp).resolve_left hn
      have h1 := (hq.dvd_iff_one_le_factorization h.cost_pos.ne').mp
        (Nat.dvd_of_mem_primeFactors hm)
      rw [one_mul]
      refine le_trans ?_ (Nat.pow_le_pow_left hb _)
      rw [show (9:ℕ) = 3^2 by decide, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, pow_zero]
    exact Nat.mul_pos (by split <;> decide) (Nat.ordProj_pos _ _)

/-- Unrestricted finite-horizon bound. Choose any set containing 3, 5 and 7.
Outside at most |S| + floor(log₃ G) labels, every prime avoids both S
and all other sources and persists with its full exponent. -/
theorem Prefix.isolated_labels (h : Prefix a b d g n) (odd : ∀ j < n, Odd (d j))
    (hs : ∀ q, q.Prime → 3 ≤ q → q < 9 → q ∈ S) :
    ∃ E : Finset ℕ, E ⊆ range n ∧ E.card ≤ S.card + Nat.log 3 (cost g n) ∧
      ∀ i < n, i ∉ E → g i = 1 ∧ ∀ p ∈ (d i).primeFactors,
        p ∉ S ∧ (b n).factorization p = (d i).factorization p ∧
        ¬p ∣ b 0 ∧ ∀ j < n, j ≠ i → ¬p ∣ d j := by
  let T := S ∪ (cost g n).primeFactors
  let E := T.biUnion (occurrences d n)
  have he : E ⊆ range n := by
    intro j hj
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hj
    exact (mem_filter.mp hp).1
  refine ⟨E, he, ?_, ?_⟩
  · have hc : (3:ℕ) ^ E.card ≤ 3 ^ S.card * cost g n := by
      calc
        _ ≤ (3:ℕ) ^ ∑ p ∈ T, (occurrences d n p).card :=
          Nat.pow_le_pow_right (by decide) card_biUnion_le
        _ = ∏ p ∈ T, (3:ℕ) ^ (occurrences d n p).card :=
          (Finset.prod_pow_eq_pow_sum _ _ _).symm
        _ ≤ ∏ p ∈ T, (if p ∈ S then 3 else 1) * p ^ (cost g n).factorization p :=
          prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hp => h.charge_hits odd hs hp)
        _ ≤ _ := by
          rw [prod_mul_distrib, prod_ite_mem T S (fun _ => 3), inter_eq_right.mpr
            (show S ⊆ T from subset_union_left), prod_const]
          exact Nat.mul_le_mul_left _ (part_le T h.cost_pos.ne')
    by_cases hle : E.card ≤ S.card
    · omega
    have heq : E.card = S.card + (E.card - S.card) := by omega
    rw [heq, pow_add, Nat.mul_le_mul_left_iff (by positivity : 0 < 3^S.card)] at hc
    have := Nat.le_log_of_pow_le (by decide : 1 < 3) hc
    omega
  · intro i hi hi'
    have hh : ∀ p ∈ (d i).primeFactors, p ∉ T := by
      intro p hp ht
      exact hi' (mem_biUnion.mpr ⟨p, ht, mem_filter.mpr ⟨mem_range.mpr hi, hp⟩⟩)
    have hm := h.whole_label hi (fun p hp ht => hh p hp (mem_union_right _ ht))
    exact ⟨hm.1, fun p hp => ⟨fun ht => hh p hp (mem_union_left _ ht), hm.2 p hp⟩⟩

end OddGreedy.Source

#print axioms OddGreedy.Source.Prefix.aggregate
#print axioms OddGreedy.Source.Prefix.aggregate_count
#print axioms OddGreedy.Source.Prefix.cancel_sq
#print axioms OddGreedy.Source.Prefix.whole_label
#print axioms OddGreedy.Source.Prefix.multiplicity
#print axioms OddGreedy.Source.Prefix.charge_hits
#print axioms OddGreedy.Source.Prefix.isolated_labels
