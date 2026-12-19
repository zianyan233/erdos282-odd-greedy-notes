import Source

/-!
# Quantitative smoothness in positive reduced odd greedy traces

For any family of finite prime sets, a cut with at most t steps of initial
exceptions gives a single estimate costing one label per available prime.
Applying it on a binary tower gives the iterated logarithm bound.
-/

namespace OddGreedy.Source

open Finset

variable {a b d g : ℕ → ℕ} {n i r t : ℕ} {S : Finset ℕ} {W : ℕ → Finset ℕ}

/-- The label recurrence below the cut. -/
theorem Prefix.label_step (h : Prefix a b d g n) (hi : i + 1 < n) :
    d i ^ 2 < 2 * d (i+1) + 2 * d i := by
  have hi' : i < n := by omega
  have h₂ : b i * d i < g i * (a (i+1) * d (i+1)) := by
    rw [h.den i hi', h.num (i+1) hi]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.lt_add_of_pos_right (Nat.mul_pos (h.gpos _ hi) (h.apos _ hi))) (h.gpos _ hi')
  have h₃ := Nat.mul_lt_mul_of_pos_right (h.gap i hi') (h.dpos _ hi)
  have h₄ := Nat.mul_lt_mul_of_pos_right (h.gap i hi') (h.dpos _ hi')
  have h₅ := congrArg (fun x => x * d i) (h.num i hi')
  apply (Nat.mul_lt_mul_left (h.apos _ hi'.le)).mp
  nlinarith only [h₂, h₃, h₄, h₅]

theorem Prefix.label_growth (h : Prefix a b d g n) (h₀ : 5 ≤ d 0)
    (hi : i+1 < n) : 4 * 2^(2^i) ≤ d (i+1) := by
  induction i with
  | zero =>
    have hs := h.label_step hi
    norm_num
    nlinarith
  | succ i ih =>
    have prev := ih (by omega)
    have hs := h.label_step hi
    have hl : 4 ≤ d (i+1) :=
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^(2^i))).trans prev
    have hu := Nat.pow_le_pow_left prev 2
    rw [pow_succ (2 : ℕ) i, pow_mul]
    nlinarith

/-- Indices at which a moving support supplies at least 1/r of log size. -/
def large (d : ℕ → ℕ) (W : ℕ → Finset ℕ) (r n : ℕ) : Finset ℕ :=
  (range n).filter (fun i => d i ≤ part (W i) (d i) ^ r)

/-- Once a label is large enough compared with the horizon, even one
r-th of its log size already beats the entire cancellation budget. -/
theorem Prefix.above_budget (h : Prefix a b d g n) (h₀ : 5 ≤ d 0)
    (hi : i ∈ large d W r n) (ht : t+1 ≤ i)
    (hr : (n + a 0) * r ≤ 2^t) :
    part (W i) (cost g n) < part (W i) (d i) := by
  obtain ⟨hi', hpart⟩ := mem_filter.mp hi
  have hg := h.label_growth (i := i-1) h₀ (by have := mem_range.mp hi'; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hg
  by_contra! hh
  have hb : part (W i) (d i) ≤ 2^(n+a 0) := by
    rw [pow_add]
    exact (((hh.trans (part_le _ h.cost_pos.ne')).trans h.cost_le).trans
      (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le))
  have h₁ := hpart.trans (Nat.pow_le_pow_left hb r)
  rw [← pow_mul] at h₁
  have h₂ : (n+a 0) * r ≤ 2^(i-1) :=
    hr.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h₃ := h₁.trans (Nat.pow_le_pow_right (by decide) h₂)
  have h₄ : 0 < 2^(2^(i-1)) := by positivity
  omega

/-- A block costs at most one label per available prime at its right cut. -/
theorem Prefix.block_count (h : Prefix a b d g n) (h₀ : 5 ≤ d 0)
    (hW : ∀ i, t+1 ≤ i → i < n → W i ⊆ S) (hr : (n + a 0) * r ≤ 2^t) :
    (large d W r n).card ≤ (large d W r (t+1)).card + (S ∩ (b n).primeFactors).card := by
  let I := (large d W r n).filter (fun i => t+1 ≤ i)
  have hi : ∀ i ∈ I, i < n := fun _ hI =>
    mem_range.mp (mem_filter.mp (mem_filter.mp hI).1).1
  have hpart : ∀ i ∈ I, part (W i) (cost g n) < part (W i) (d i) :=
    fun _ hI => h.above_budget h₀ (mem_filter.mp hI).1 (mem_filter.mp hI).2 hr
  have hm := h.moving_count hi hpart
  have hs : (I.biUnion W) ∩ (b n).primeFactors ⊆ S ∩ (b n).primeFactors := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := mem_inter.mp hp
    obtain ⟨i, hI, h₃⟩ := mem_biUnion.mp h₁
    exact mem_inter.mpr ⟨hW i (mem_filter.mp hI).2 (hi i hI) h₃, h₂⟩
  have sub : large d W r n ⊆ large d W r (t+1) ∪ I := by
    intro i hi'
    rcases lt_or_ge i (t+1) with ht | ht
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_range.mpr ht, (mem_filter.mp hi').2⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi', ht⟩))
  have hc := (card_le_card sub).trans (card_union_le _ _)
  exact hc.trans (Nat.add_le_add_left (hm.trans (card_le_card hs)) _)

lemma card_large_le (d : ℕ → ℕ) (W : ℕ → Finset ℕ) (r n : ℕ) :
    (large d W r n).card ≤ n := by
  unfold large
  exact (card_filter_le _ _).trans (card_range _).le

/-- Single-cut estimate, logarithmic in the horizon plus the support size. -/
theorem Prefix.one_cut (h : Prefix a b d g n) (h₀ : 5 ≤ d 0)
    (hW : ∀ i < n, W i ⊆ S) (r : ℕ) :
    (large d W r n).card ≤ Nat.log 2 ((n + a 0) * r) + 2 +
      (S ∩ (b n).primeFactors).card := by
  have hc := h.block_count (W := W) h₀ (fun i _ hi => hW i hi)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((n + a 0) * r)).le
  exact hc.trans (Nat.add_le_add_right (card_large_le _ _ _ _) _)

/-- Binary tower of height k. -/
def tower : ℕ → ℕ
  | 0 => 1
  | k+1 => 2^(tower k)

lemma tower_ge (k : ℕ) : k+1 ≤ tower k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [tower]
    exact Nat.succ_le_of_lt (ih.trans_lt Nat.lt_two_pow_self)

lemma tower_exists (n : ℕ) : ∃ k, n ≤ tower k := ⟨n, (Nat.le_succ _).trans (tower_ge n)⟩

/-- Least k with n at most the binary tower of height k. -/
def logStar (n : ℕ) : ℕ := Nat.find (tower_exists n)

/-- A fixed offset independent of the horizon and support. -/
def offset (x r : ℕ) := 2*r + x + 4

lemma square_le_pow {c : ℕ} (hc : 4 ≤ c) : c^2 ≤ 2^c := by
  induction c, hc using Nat.le_induction with
  | base => decide
  | succ c hc ih =>
    rw [pow_succ (2 : ℕ) c]
    nlinarith

lemma block_fit {x k : ℕ} (hn : n ≤ offset x r + tower (k+1) + 1) :
    (n + x) * r ≤ 2^(offset x r + tower k) := by
  let c := offset x r
  have hc : 4 ≤ c := by unfold c offset; omega
  have hc' : x+2 ≤ c := by unfold c offset; omega
  have hr : 2*r ≤ c := by unfold c offset; omega
  have hpos : 0 < 2^(tower k) := by positivity
  have h₁ : (c + x + 2) * r ≤ c^2 := by
    nlinarith [Nat.mul_le_mul_right r hc', Nat.mul_le_mul_left c hr]
  have h₂ : n + x ≤ (c + x + 2) * 2^(tower k) := by
    rw [tower] at hn
    change n ≤ c + 2^(tower k) + 1 at hn
    nlinarith [Nat.mul_le_mul_left (c+x+1) hpos]
  rw [pow_add]
  calc
    (n + x) * r ≤ ((c+x+2) * 2^(tower k)) * r := Nat.mul_le_mul_right _ h₂
    _ = ((c+x+2) * r) * 2^(tower k) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (h₁.trans (square_le_pow hc))

/-- A separate support budget for every tower block. The blocks begin at
offset + tower j + 1 and end just before offset + tower (j+1) + 1. -/
theorem Prefix.tower_blocks (h : Prefix a b d g n) (h₀ : 5 ≤ d 0)
    {k : ℕ} (hn : n ≤ offset (a 0) r + tower k + 1) (U : ℕ → Finset ℕ)
    (hW : ∀ j < k, ∀ i < n, offset (a 0) r + tower j + 1 ≤ i →
      i < offset (a 0) r + tower (j+1) + 1 → W i ⊆ U j) :
    (large d W r n).card ≤ offset (a 0) r + 2 + ∑ j ∈ range k, (U j).card := by
  induction k generalizing n with
  | zero =>
    simp only [tower] at hn
    exact (card_large_le _ _ _ _).trans (by omega)
  | succ k ih =>
    rw [sum_range_succ, ← add_assoc]
    let cut := offset (a 0) r + tower k + 1
    have prev (m : ℕ) (hm : m ≤ n) (hcut : m ≤ cut) :
        (large d W r m).card ≤ offset (a 0) r + 2 + ∑ j ∈ range k, (U j).card :=
      ih (h.take hm) hcut
        (fun j hj i hi => hW j (by omega) i (hi.trans_le hm))
    rcases le_total n cut with hsmall | hbig
    · exact (prev n le_rfl hsmall).trans (Nat.le_add_right _ _)
    have hblock : ∀ i, cut ≤ i → i < n → W i ⊆ U k :=
      fun i hi hlt => hW k (Nat.lt_succ_self _) i hlt hi (hlt.trans_le hn)
    have hc := h.block_count h₀ hblock (block_fit hn)
    exact hc.trans (Nat.add_le_add (prev cut hbig le_rfl) (card_le_card inter_subset_left))

/-- Smoothness bound for arbitrary supports contained in S. -/
theorem Prefix.iterated_bound (h : Prefix a b d g n) (h₀ : 5 ≤ d 0)
    (hW : ∀ i < n, W i ⊆ S) (r : ℕ) :
    (large d W r n).card ≤ offset (a 0) r + 2 + logStar n * S.card := by
  have hn : n ≤ offset (a 0) r + tower (logStar n) + 1 := by
    have hs : n ≤ tower (logStar n) := Nat.find_spec (tower_exists n)
    omega
  have ht := h.tower_blocks (W := W) h₀ hn (fun _ => S)
    (fun _ _ i hi _ _ => hW i hi)
  simpa using ht

/-- Real logarithmic threshold. -/
noncomputable def smooth (d : ℕ → ℕ) (W : ℕ → Finset ℕ) (θ : ℝ) (n : ℕ) : Finset ℕ :=
  (range n).filter (fun i => θ * Real.log (d i) ≤ Real.log (part (W i) (d i)))

lemma Prefix.smooth_subset (h : Prefix a b d g n) {θ : ℝ}
    (hr : 1 ≤ (r : ℝ) * θ) : smooth d W θ n ⊆ large d W r n := by
  intro i hi
  obtain ⟨hi, hs⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi, ?_⟩
  have hd : 0 < (d i : ℝ) := by exact_mod_cast h.dpos i (mem_range.mp hi)
  have hp : 0 < (part (W i) (d i) : ℝ) := by exact_mod_cast part_pos _ _
  have hl : Real.log (d i) ≤ Real.log ((part (W i) (d i) : ℝ)^r) := by
    rw [Real.log_pow]
    calc
      Real.log (d i) ≤ ((r : ℝ) * θ) * Real.log (d i) :=
        le_mul_of_one_le_left (Real.log_natCast_nonneg _) hr
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hs (by positivity)
  exact_mod_cast (Real.log_le_log_iff hd (by positivity)).mp hl

/-- Uniform finite-horizon theorem. Both the iterated and ordinary logarithm
estimates hold, with no bound on rises, prime sizes, or support growth. -/
theorem smoothness {θ : ℝ} (hθ : 0 < θ) (a₀ : ℕ) :
    ∃ C : ℕ, ∀ {a b d g : ℕ → ℕ} {n : ℕ} {S : Finset ℕ} {W : ℕ → Finset ℕ},
      Prefix a b d g n → a 0 = a₀ → 5 ≤ d 0 → (∀ i < n, W i ⊆ S) →
      (smooth d W θ n).card ≤ C + min (logStar n * S.card)
        (Nat.log 2 (n + a₀) + (S ∩ (b n).primeFactors).card) := by
  obtain ⟨r, hr⟩ := exists_nat_ge θ⁻¹
  have hmul : 1 ≤ (r : ℝ) * θ := (inv_le_iff_one_le_mul₀ hθ).mp hr
  refine ⟨offset a₀ r + 2, ?_⟩
  intro a b d g n S W h ha h₀ hW
  subst a₀
  have hl := card_le_card (h.smooth_subset (W := W) hmul)
  have hb := h.iterated_bound h₀ hW r
  have hc := h.one_cut h₀ hW r
  have hpow : (n + a 0) * r < 2^(Nat.log 2 (n + a 0) + 1 + r) := by
    rw [pow_add]
    have hr' : 0 < (2 : ℕ)^r := by positivity
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide) _) hr')
  have hlog : Nat.log 2 ((n + a 0) * r) < Nat.log 2 (n + a 0) + 1 + r := by
    by_cases hz : (n + a 0) * r = 0
    · simp [hz]
    exact Nat.log_lt_of_lt_pow hz hpow
  unfold offset at *
  omega

end OddGreedy.Source

#print axioms OddGreedy.Source.Prefix.label_growth
#print axioms OddGreedy.Source.Prefix.one_cut
#print axioms OddGreedy.Source.Prefix.tower_blocks
#print axioms OddGreedy.Source.Prefix.iterated_bound
#print axioms OddGreedy.Source.smoothness
