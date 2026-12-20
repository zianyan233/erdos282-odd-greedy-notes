import AuditR2

/-!
# Consecutive numerators with large prime support on an unbounded tail

This auxiliary observation applies to any constant additive rise cap.
A block of consecutive integers with many prime factors is obtained by
shifting a shorter certificate by a common multiple of all their squares.
A sufficiently high first crossing forces a consecutive run in this block.
-/

open Finset OddAudit Filter Erdos282
namespace OddSynthesis

/-- Intervals of arbitrary length in which every entry has at least k
distinct prime factors. The construction does not use prime distribution. -/
theorem rich_interval (k W H : ℕ) :
    ∃ m > H, ∀ j < W, k ≤ (m+j).primeFactors.card := by
  induction k with
  | zero => exact ⟨H+1,by omega,fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨m,hm,h⟩ := ih
    have hm₀ : 0 < m := by omega
    let P := ∏ j ∈ range W, (m+j)^2
    have hp : 0 < P := prod_pos fun j _ => by positivity
    refine ⟨m+P,by omega,?_⟩
    intro j hj
    have hd : (m+j)^2 ∣ P := dvd_prod_of_mem (fun i => (m+i)^2) (mem_range.mpr hj)
    obtain ⟨d,hd⟩ := hd
    have hd' : 0 < d := Nat.pos_of_ne_zero (by intro e; simp [hd,e] at hp)
    let q := (m+j)*d+1
    have hq : 1 < q := by
      unfold q
      have : 0 < (m+j)*d := by positivity
      omega
    have cop : (m+j).Coprime q := by
      apply Nat.coprime_of_dvd
      intro p pp ha hb
      have : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left ha d)).mpr hb
      exact pp.not_dvd_one this
    have eq : m+P+j = (m+j)*q := by unfold q; rw [hd]; ring
    have hh : 0 < q.primeFactors.card := card_pos.mpr (Nat.nonempty_primeFactors.mpr hq)
    rw [eq,cop.primeFactors_mul,card_union_of_disjoint cop.disjoint_primeFactors]
    have := h j hj
    omega

variable {a b d g : ℕ → ℕ} {w : ℕ}

private lemma slope (up : ∀ i, a (i+1) ≤ a i+w) {i t : ℕ} (hi : i ≤ t) :
    a t + w*i ≤ a i + w*t := by
  induction t, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    rw [Nat.mul_succ]
    have := up t
    omega

private lemma above {z k Y : ℕ} (h : k+Y ≤ z.primeFactors.card) :
    k ≤ (z.primeFactors.filter (Y ≤ ·)).card := by
  have hsub : z.primeFactors ⊆ range Y ∪ z.primeFactors.filter (Y ≤ ·) := by
    intro p hp
    rcases lt_or_ge p Y with hl|hl
    · exact mem_union.mpr (.inl (mem_range.mpr hl))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hp,hl⟩))
  have := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at this
  omega

/-- Every high crossing forces long runs inside a single interval.
All symbols of the run have many large primes, with cancellation one
on every step connecting them. -/
theorem rich_runs (h : Trace a b d g) (up : ∀ i, a (i+1) ≤ a i+w)
    (grow : ∀ N H, ∃ j ≥ N, H ≤ a j) (N Y k r : ℕ) :
    ∃ i ≥ N, (∀ j ≤ r, k ≤ ((a (i+j)).primeFactors.filter (Y ≤ ·)).card) ∧
      ∀ j < r, g (i+j) = 1 := by
  let W := w*r+w+1
  obtain ⟨m,hm,rich⟩ := rich_interval (k+Y) W (a N + 2*W)
  have large := grow N (m+w*r)
  let t := Nat.find large
  have ht : N ≤ t ∧ m+w*r ≤ a t := Nat.find_spec large
  have after : N+r < t := by
    by_contra! he
    have hs := slope up ht.1
    have he' := Nat.mul_le_mul_left w he
    rw [mul_add] at he'
    omega
  have prior (j : ℕ) (hj : N ≤ j) (hj' : j < t) : a j < m+w*r :=
    lt_of_not_ge fun e => Nat.find_min large hj' ⟨hj,e⟩
  have block (j : ℕ) (hj : j ≤ r) : m ≤ a (t-r+j) ∧ a (t-r+j) < m+W := by
    have hs := slope up (show t-r+j ≤ t by omega)
    have hw := Nat.mul_le_mul_left w (show t ≤ t-r+j+r by omega)
    rw [mul_add] at hw
    constructor
    · omega
    rcases lt_or_eq_of_le (show t-r+j ≤ t by omega) with hu|hu
    · have := prior _ (by omega) hu
      unfold W
      omega
    rw [hu]
    have hp := prior (t-1) (by omega) (by omega)
    have hu' := up (t-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hu'
    unfold W
    omega
  refine ⟨t-r,by omega,?_,?_⟩
  · intro j hj
    obtain ⟨hl,hu⟩ := block j hj
    have hr := rich (a (t-r+j)-m) (by omega)
    rw [Nat.add_sub_of_le hl] at hr
    exact above hr
  · intro j hj
    let i := t-r+j
    have iu : a i < m+W := (block j hj.le).2
    have il : m ≤ a (i+1) := (block (j+1) hj).1
    have hs := (h.step i).gap
    have ho := Nat.odd_iff.mp (h.step i).odd.1
    change g i = 1
    by_contra hn
    have := Nat.mul_le_mul_right (a (i+1)) (show 3 ≤ g i by omega)
    omega

theorem upstream_rich {x : ℚ} {s : ℕ}
    (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (bad : ¬ (greedyUnitFractionRem {i | Odd i} x =ᶠ[atTop] 0))
    (up : ∀ i, A x s (i+1) ≤ A x s i+w)
    (grow : ∀ N H, ∃ j ≥ N, H ≤ A x s j) :
    ∃ d g, Trace (A x s) (B x s) d g ∧ ∀ N Y k r : ℕ,
      ∃ i ≥ N, (∀ j ≤ r, k ≤ ((A x s (i+j)).primeFactors.filter (Y ≤ ·)).card) ∧
      ∀ j < r, g (i+j) = 1 := by
  obtain ⟨d,g,h⟩ := upstream hx ho bad hs
  exact ⟨d,g,h,rich_runs h up grow⟩

/-- There is no fixed numerical ceiling hypothesis. A uniform gap bound
between terms with few primes suffices for boundedness. -/
theorem bounded_of_frequent_sparse {x : ℚ} {s : ℕ}
    (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (up : ∀ i, A x s (i+1) ≤ A x s i+w)
    (N Y k r : ℕ)
    (often : ∀ i ≥ N, ∃ j ≤ r, (((A x s (i+j)).primeFactors.filter (Y ≤ ·)).card < k)) :
    ∃ H, ∀ j, A x s j ≤ H := by
  by_contra! unbounded
  have grow (n M : ℕ) : ∃ j ≥ n, M ≤ A x s j := by
    obtain ⟨j,hj⟩ := unbounded (M + ∑ i ∈ range n, A x s i)
    refine ⟨j,?_,by omega⟩
    by_contra! lt
    have hh := single_le_sum (f := A x s) (fun _ _ => Nat.zero_le _) (mem_range.mpr lt)
    omega
  have bad : ¬ (greedyUnitFractionRem {i | Odd i} x =ᶠ[atTop] 0) := by
    intro hz
    obtain ⟨u,hu⟩ := eventually_atTop.mp hz
    obtain ⟨j,hj,hp⟩ := grow u 1
    have he : greedyUnitFractionRem {i | Odd i} x (s+j) = 0 := hu _ (by omega)
    simp [A,OddGreedy.Forced.U,OddGreedy.Forced.num,he] at hp
  obtain ⟨_,_,_,runs⟩ := upstream_rich hx ho hs bad up grow
  obtain ⟨i,hi,rich,_⟩ := runs N Y k r
  obtain ⟨j,hj,low⟩ := often i hi
  exact low.not_ge (rich j hj)

#print axioms bounded_of_frequent_sparse
#print axioms rich_interval
#print axioms rich_runs
#print axioms upstream_rich
end OddSynthesis
