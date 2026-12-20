import Pincer
import Rotation
import BudgetR2

/-!
# Prime-power choices versus pure choices at a moving horizon

Impure prime powers of height above the total cancellation are indexed by
distinct primes from the exceptional set. Pure choices with a second prime
are charged to excess denominator support.
-/

open Filter Erdos282 Finset
namespace OddGreedy.Source.Pincer

def powers (d : ℕ → ℕ) (n : ℕ) : Finset ℕ :=
  (range n).filter fun i => (d i).primeFactors.card = 1

theorem mem_powers {d : ℕ → ℕ} {n i : ℕ} :
    i ∈ powers d n ↔ i < n ∧ IsPrimePow (d i) := by
  rw [powers,mem_filter,mem_range,isPrimePow_iff_card_primeFactors_eq_one]

variable {a b d g : ℕ → ℕ} {n Y C t i : ℕ}

lemma bad_primes (hy : 1 < Y) (hc : 0 < C) :
    (Y.primesLE ∪ C.primeFactors).card ≤ Y.primeCounting + Nat.log Y C := by
  let T := C.primeFactors \ Y.primesLE
  have hT : T.card ≤ Nat.log Y C := by
    apply Nat.le_log_of_pow_le hy
    refine le_trans ?_ (part_le T hc.ne')
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hm
    have he := (hpr.dvd_iff_one_le_factorization hc.ne').mp hd
    have hl : Y ≤ p := le_of_not_gt fun h => hn (Nat.mem_primesLE.mpr ⟨h.le,hpr⟩)
    exact hl.trans (Nat.le_self_pow (by omega) _)
  have sub : Y.primesLE ∪ C.primeFactors ⊆ Y.primesLE ∪ T := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · exact mem_union_left _ hp
    by_cases hs : p ∈ Y.primesLE
    · exact mem_union_left _ hs
    exact mem_union_right _ (mem_sdiff.mpr ⟨hp,hs⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.primesLE_card_eq_primeCounting] at h
  exact h.trans (Nat.add_le_add_left hT _)

private lemma tall (h : Prefix a b d g n) (hd : 5 ≤ d 0)
    (ht : cost g n ≤ 2^(2^t)) (hi : i < n) (hl : t < i) : cost g n < d i := by
  have hg := h.label_growth (i := i-1) hd (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hg
  have hv : 2^(2^t) ≤ (2:ℕ)^(2^(i-1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  have hc := h.cost_pos
  omega

/-- Even without assumptions on rises or support, impure prime powers
cost at most the number of bad primes plus the early labels. -/
theorem impure_powers (h : Prefix a b d g n) (hd : 5 ≤ d 0)
    (ht : cost g n ≤ 2^(2^t)) (hy : 1 < Y) :
    (powers d n ∩ marked d g n Y).card ≤ Y.primeCounting + Nat.log Y (cost g n) + (t+1) := by
  let S := Y.primesLE ∪ (cost g n).primeFactors
  let I := (range n).filter fun i => part S (cost g n) < part S (d i)
  have sub : powers d n ∩ marked d g n Y ⊆ I ∪ range (t+1) := by
    intro i hi
    obtain ⟨hm,hb⟩ := mem_inter.mp hi
    obtain ⟨hr,hc⟩ := mem_filter.mp hm
    rcases le_or_gt i t with hl|hl
    · exact mem_union_right _ (mem_range.mpr (by omega))
    obtain ⟨p,hp,hj⟩ := mem_biUnion.mp hb
    have hpd : p ∈ (d i).primeFactors := (mem_filter.mp hj).2
    have hs : (d i).primeFactors ⊆ S := by
      obtain ⟨q,hq⟩ := card_eq_one.mp hc
      rw [hq,mem_singleton] at hpd
      rw [hq,← hpd]
      exact singleton_subset_iff.mpr hp
    have hf : d i ≤ part S (d i) := by
      have he : d i = part (d i).primeFactors (d i) :=
        Nat.prod_primeFactors_pow_factorization (h.dpos i (mem_range.mp hr)).ne'
      exact he.le.trans (part_mono hs (d i))
    have hh := tall h hd ht (mem_range.mp hr) hl
    exact mem_union_left _ (mem_filter.mpr ⟨hr,lt_of_le_of_lt
      (part_le S h.cost_pos.ne') (hh.trans_le hf)⟩)
  have he := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at he
  have hi : I.card ≤ S.card := (h.source_count S).trans (card_le_card inter_subset_left)
  exact he.trans (Nat.add_le_add_right (hi.trans (bad_primes hy h.cost_pos)) _)

private lemma supported (h : Prefix a b d g n) (hd : 5 ≤ d 0) (hi : i ∈ range n) :
    0 < (d i).primeFactors.card := by
  apply card_pos.mpr
  apply Nat.nonempty_primeFactors.mpr
  cases i with
  | zero => omega
  | succ i =>
    have hh := h.label_growth hd (mem_range.mp hi)
    have hp : 0 < (2:ℕ)^2^i := by positivity
    omega

theorem mass_count (h : Prefix a b d g n) (hd : 5 ≤ d 0) :
    2*n ≤ OddBudget.mass d n + (powers d n).card := by
  have per (i) (hi : i ∈ range n) :
      2 ≤ (d i).primeFactors.card + if (d i).primeFactors.card = 1 then 1 else 0 := by
    have := supported h hd hi
    split <;> omega
  have hs := sum_le_sum per
  simpa only [sum_add_distrib,sum_const,smul_eq_mul,card_range,mul_comm n 2,
    sum_boole,Nat.cast_id,OddBudget.mass,powers] using hs

/-- Both bounds use the same notion of purity and the same horizon. -/
theorem sandwich (h : Prefix a b d g n) (hd : 5 ≤ d 0)
    (ht : cost g n ≤ 2^(2^t)) (hy : 1 < Y) :
    n + (pure d g n Y).card ≤ (b n).primeFactors.card + (powers d n).card + (t+1) ∧
    (powers d n).card ≤ (pure d g n Y).card + Y.primeCounting +
      Nat.log Y (cost g n) + (t+1) ∧
    2*n ≤ OddBudget.mass d n + (pure d g n Y).card + Y.primeCounting +
      Nat.log Y (cost g n) + (t+1) := by
  have ps : pure d g n Y ⊆ range n := sdiff_subset
  have hc : ∀ i ∈ pure d g n Y, (d i).Coprime (cost g n) := by
    intro i hi
    apply Nat.coprime_of_dvd
    intro p hpr hdv hg
    have hm := mem_sdiff.mp hi
    have hx : p ∈ (d i).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpr,hdv,(h.dpos i (mem_range.mp hm.1)).ne'⟩
    have hq := Nat.mem_primeFactors.mpr ⟨hpr,hg,h.cost_pos.ne'⟩
    exact hm.2 (mem_biUnion.mpr ⟨p,mem_union_right _ hq,mem_filter.mpr ⟨hm.1,hx⟩⟩)
  have h1 := coprime_bonus h hd ht _ ps hc
  have h2 : (pure d g n Y \ powers d n).card ≤
      ∑ i ∈ pure d g n Y, ((d i).primeFactors.card - 1) := by
    rw [card_eq_sum_ones]
    apply le_trans _ (sum_le_sum_of_subset (f := fun i => (d i).primeFactors.card - 1)
      (show pure d g n Y \ powers d n ⊆ pure d g n Y from sdiff_subset))
    apply sum_le_sum
    intro i hi
    obtain ⟨hm,hq⟩ := mem_sdiff.mp hi
    have hn : (d i).primeFactors.card ≠ 1 := fun e => hq (mem_filter.mpr ⟨ps hm,e⟩)
    have := supported h hd (ps hm)
    omega
  have sub : powers d n ⊆ pure d g n Y ∪ (powers d n ∩ marked d g n Y) := by
    intro i hi
    by_cases hm : i ∈ marked d g n Y
    · exact mem_union_right _ (mem_inter.mpr ⟨hi,hm⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_filter.mp hi).1,hm⟩)
  have h3 := (card_le_card sub).trans (card_union_le _ _)
  have h4 := le_card_sdiff (powers d n) (pure d g n Y)
  have h5 := impure_powers h hd ht hy
  have h6 := mass_count h hd
  omega

/-- The pure choices as read off the actual upstream prefix. -/
noncomputable def pureAt (x : ℚ) (n Y : ℕ) : Finset ℕ :=
  range n \ (Y.primesLE ∪ (cancelled x n).primeFactors).biUnion (occurrences (labels x) n)

theorem upstream_sandwich {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (ht : n + A x 0 ≤ 2^t) (hy : 1 < Y) :
    n + (pureAt x n Y).card ≤ (B x n).primeFactors.card + (powers (labels x) n).card + (t+1) ∧
    (powers (labels x) n).card ≤ (pureAt x n Y).card + Y.primeCounting +
      Nat.log Y (cancelled x n) + (t+1) ∧
    2*n ≤ OddBudget.mass (labels x) n + (pureAt x n Y).card + Y.primeCounting +
      Nat.log Y (cancelled x n) + (t+1) := by
  obtain ⟨g,hd,h,hg⟩ := actual hx ho bad
  have hc : cost g n ≤ 2^(2^t) := calc
    _ ≤ 2^n * A x 0 := (h n).cost_le
    _ ≤ 2^n * 2^(A x 0) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2^(n + A x 0) := (pow_add _ _ _).symm
    _ ≤ 2^(2^t) := Nat.pow_le_pow_right (by decide) ht
  unfold pureAt
  rw [hg]
  exact sandwich (h n) hd hc hy

end OddGreedy.Source.Pincer

#print axioms OddGreedy.Source.Pincer.impure_powers
#print axioms OddGreedy.Source.Pincer.mass_count
#print axioms OddGreedy.Source.Pincer.sandwich
#print axioms OddGreedy.Source.Pincer.upstream_sandwich
