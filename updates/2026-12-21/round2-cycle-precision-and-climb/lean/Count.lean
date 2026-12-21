import Stock

/-!
# A linear bound for the exceptional choices on a quadratic-length interval
-/

namespace OddGreedy.PowerTest.Signal
open OddAudit OddSynthesis Burn Pressure Finset
set_option maxHeartbeats 2400000
variable {a b d g : ℕ → ℕ} {p n l m C N t : ℕ}

def splitsOn (d : ℕ → ℕ) (l m : ℕ) :=
  (Ico l m).filter fun i => 2 ≤ (d i).primeFactors.card

lemma add_factors (h : Trace a b d g) (lt : l ≤ m)
    (one : ∀ i, l ≤ i → i < m → g i = 1) :
    (b l).primeFactors.card + (m-l) + (splitsOn d l m).card ≤ (b m).primeFactors.card := by
  induction m, lt using Nat.le_induction with
  | base => simp [splitsOn]
  | succ m le ih =>
    have fee := one m le (by omega)
    have ih' := ih (fun i hi hi' => one i hi (by omega))
    have nb := ((h.apos m).trans (h.proper m)).ne'
    have nd := h.dlarge m
    have dis : Disjoint (b m).primeFactors (d m).primeFactors := by
      apply disjoint_left.mpr
      intro q hb hd
      exact Burn.fresh h fee (Nat.prime_of_mem_primeFactors hd)
        (Nat.dvd_of_mem_primeFactors hd) (Nat.dvd_of_mem_primeFactors hb)
    rw [multiply h fee,Nat.primeFactors_mul nb (by omega),card_union_of_disjoint dis]
    have hpos := card_pos.mpr (Nat.nonempty_primeFactors.mpr nd)
    have sub : splitsOn d l (m+1) ⊆ insert m (splitsOn d l m) := by
      intro i hi
      obtain ⟨mem,large⟩ := mem_filter.mp hi
      obtain ⟨lo,hi⟩ := mem_Ico.mp mem
      exact mem_insert.mpr (or_iff_not_imp_left.mpr fun ne =>
        mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,by omega⟩,large⟩)
    by_cases big : 2 ≤ (d m).primeFactors.card
    · have cnt := (card_le_card sub).trans (card_insert_le _ _)
      omega
    have sub' : splitsOn d l (m+1) ⊆ splitsOn d l m := by
      intro i hi
      exact (mem_insert.mp (sub hi)).resolve_left fun eq => big (eq ▸ (mem_filter.mp hi).2)
    have := card_le_card sub'
    omega

theorem stock_upper (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (hu : ¬ ∃ M, ∀ j, a j ≤ M) (hf : FloorAt a b N C)
    (late : N ≤ n) (cap : a n ≤ p^2) (lp : 20*(N+5+(b 0+1)*gapK C) ≤ p)
    (avoid : ∀ q, q.Prime → 20*q ≤ p → q ∣ b n → q = 3) :
    (b n).primeFactors.card ≤ n+1 := by
  let S := (b n).primeFactors.filter (fun q => p < 20*q)
  have count : S.card ≤ 1*n := by
    refine pack (M := gapK C) (B := b 0+1) (v := 1) (r := 1) (u := 2) (l := 1)
      (n := n) (by unfold gapK; omega) (by have := h.proper 0; omega)
      (by decide) ?_ ?_ ?_ (by decide) (by decide) (by omega)
    · intro q hq
      have := (mem_filter.mp hq).2
      omega
    · intro q hq
      have := Nat.le_of_dvd ((h.apos n).trans (h.proper n))
        (Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1)
      have := Pressure.height h n
      omega
    · intro q hq r hr lt
      obtain ⟨mq,pq⟩ := mem_filter.mp hq
      obtain ⟨mr,_⟩ := mem_filter.mp hr
      rw [pow_one,pow_one]
      exact (square_gap h rise hu hf late (Nat.prime_of_mem_primeFactors mq)
        (Nat.prime_of_mem_primeFactors mr) lt (by omega) (Nat.dvd_of_mem_primeFactors mq)
        (Nat.dvd_of_mem_primeFactors mr)
        (cap.trans (by nlinarith only [Nat.pow_le_pow_left pq.le 2]))).le
  have sub : (b n).primeFactors ⊆ S ∪ {3} := by
    intro q hq
    rcases lt_or_ge p (20*q) with hq'|hq'
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hq,hq'⟩))
    exact mem_union.mpr (Or.inr (mem_singleton.mpr (avoid q (Nat.prime_of_mem_primeFactors hq)
      hq' (Nat.dvd_of_mem_primeFactors hq))))
  have sz := (card_le_card sub).trans (card_union_le _ _)
  rw [card_singleton] at sz
  omega

theorem split_bound (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (hu : ¬ ∃ M, ∀ j, a j ≤ M) (hf : FloorAt a b N C)
    (hd : 5 ≤ d 0) (blk : Band a b d g p l m) (late : N ≤ l)
    (cap : ∀ i ≤ m, a i ≤ p^2) (lp : 20*(N+5+(b 0+1)*gapK C) ≤ p)
    (pt : p ≤ 2^t) :
    (splitsOn d l m).card ≤ 4*t+2 := by
  have lo := stock_lower (n := l) h hd (by omega : 0 < p) pt
    (fun i hi => cap i (by have := blk.time; omega))
  have hi := stock_upper h rise hu hf (late.trans blk.time.le) (cap m le_rfl) lp
    (blk.avoid m blk.time.le le_rfl)
  have add := add_factors h blk.time.le blk.one
  omega

end OddGreedy.PowerTest.Signal
