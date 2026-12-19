import FormalConjectures.ErdosProblems.«282»

/-!
# Unique sources and smoothness in reduced odd greedy traces

The input is the finite list of positive reduced step equations. The proof
allows arbitrary finite sets of primes, which can even depend on the index.
The odd greedy application uses the excess bound at each fresh step.
-/

namespace OddGreedy.Source

open Finset

/-- Data through the positive cut at time n. The last label is at time n-1. -/
structure Prefix (a b d g : ℕ → ℕ) (n : ℕ) : Prop where
  apos : ∀ i ≤ n, 0 < a i
  bpos : ∀ i ≤ n, 0 < b i
  red : ∀ i ≤ n, (a i).Coprime (b i)
  dpos : ∀ i < n, 0 < d i
  gpos : ∀ i < n, 0 < g i
  num : ∀ i < n, a i * d i = b i + g i * a (i+1)
  den : ∀ i < n, b i * d i = g i * b (i+1)
  gap : ∀ i < n, g i * a (i+1) < 2 * a i

/-- Cumulative cancellations up to a cut. -/
def cost (g : ℕ → ℕ) (n : ℕ) : ℕ := ∏ i ∈ range n, g i

/-- The part of x supported on S, ignoring any nonprimes. -/
def part (S : Finset ℕ) (x : ℕ) : ℕ := ∏ p ∈ S, p ^ x.factorization p

variable {a b d g : ℕ → ℕ} {m n i j p : ℕ}

theorem Prefix.take (h : Prefix a b d g n) (hm : m ≤ n) : Prefix a b d g m where
  apos i hi := h.apos i (hi.trans hm)
  bpos i hi := h.bpos i (hi.trans hm)
  red i hi := h.red i (hi.trans hm)
  dpos i hi := h.dpos i (hi.trans_le hm)
  gpos i hi := h.gpos i (hi.trans_le hm)
  num i hi := h.num i (hi.trans_le hm)
  den i hi := h.den i (hi.trans_le hm)
  gap i hi := h.gap i (hi.trans_le hm)

theorem Prefix.cost_pos (h : Prefix a b d g n) : 0 < cost g n :=
  prod_pos (fun i hi => h.gpos i (mem_range.mp hi))

theorem Prefix.balance (h : Prefix a b d g n) :
    b n * cost g n = b 0 * ∏ i ∈ range n, d i := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    have prev := ih (h.take (Nat.le_succ n))
    rw [cost, prod_range_succ, prod_range_succ]
    change b (n+1) * (cost g n * g n) = _
    calc
      _ = (g n * b (n+1)) * cost g n := by ring
      _ = b 0 * ((∏ i ∈ range n, d i) * d n) := by
        rw [← h.den n (by omega), ← mul_assoc, ← prev]
        ring

theorem Prefix.budget (h : Prefix a b d g n) : cost g n * a n ≤ 2^n * a 0 := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    have prev := ih (h.take (Nat.le_succ n))
    rw [cost, prod_range_succ, mul_assoc, pow_succ]
    calc
      _ ≤ cost g n * (2 * a n) := Nat.mul_le_mul_left _ (h.gap n (by omega)).le
      _ = 2 * (cost g n * a n) := by ring
      _ ≤ 2 * (2^n * a 0) := Nat.mul_le_mul_left _ prev
      _ = _ := by ring

theorem Prefix.cost_le (h : Prefix a b d g n) : cost g n ≤ 2^n * a 0 :=
  le_trans (Nat.le_mul_of_pos_right _ (h.apos n le_rfl)) h.budget

/-- The prime valuation at the output cannot exceed both input valuations. -/
theorem Prefix.max_step (h : Prefix a b d g n) (hi : i < n) (hp : p.Prime) :
    (b (i+1)).factorization p ≤ max ((b i).factorization p) ((d i).factorization p) := by
  let k := min ((b i).factorization p) ((d i).factorization p)
  have hb := (h.bpos i hi.le).ne'
  have hd := (h.dpos i hi).ne'
  have hg := (h.gpos i hi).ne'
  have he := (h.bpos (i+1) hi).ne'
  have h₁ : p^k ∣ b i := (hp.pow_dvd_iff_le_factorization hb).mpr (min_le_left _ _)
  have h₂ : p^k ∣ d i := (hp.pow_dvd_iff_le_factorization hd).mpr (min_le_right _ _)
  have h₃ : p^k ∣ g i * a (i+1) := by
    apply (Nat.dvd_add_iff_right h₁).mpr
    rw [← h.num i hi]
    exact dvd_mul_of_dvd_right h₂ _
  have h₄ : p^k ∣ g i * b (i+1) := by
    rw [← h.den i hi]
    exact dvd_mul_of_dvd_left h₁ _
  have h₅ := Nat.dvd_gcd h₃ h₄
  rw [Nat.gcd_mul_left, (h.red _ hi).gcd_eq_one, mul_one] at h₅
  have hv := (hp.pow_dvd_iff_le_factorization hg).mp h₅
  have eq := congrArg (fun x : ℕ => x.factorization p) (h.den i hi)
  simp only [Nat.factorization_mul hb hd, Nat.factorization_mul hg he, Finsupp.add_apply] at eq
  unfold k at hv
  omega

theorem Prefix.envelope (h : Prefix a b d g n) (hp : p.Prime) :
    (b n).factorization p ≤ (b 0).factorization p ∨
    ∃ i < n, (b n).factorization p ≤ (d i).factorization p := by
  induction n with
  | zero => exact Or.inl le_rfl
  | succ n ih =>
    rcases le_max_iff.mp (h.max_step (Nat.lt_succ_self n) hp) with h₁ | h₁
    · rcases ih (h.take (Nat.le_succ n)) with h₂ | ⟨i, hi, h₂⟩
      · exact Or.inl (h₁.trans h₂)
      · exact Or.inr ⟨i, by omega, h₁.trans h₂⟩
    · exact Or.inr ⟨n, Nat.lt_succ_self n, h₁⟩

/-- When the local cost is below an input valuation, the output carries
at least this valuation. Either the current denominator or the new label
can be used as the input. -/
theorem Prefix.preserve (h : Prefix a b d g n) (hi : i < n) (hp : p.Prime) {k : ℕ}
    (hk : k ≤ (b i).factorization p ∨ k ≤ (d i).factorization p)
    (hc : (g i).factorization p ≤ k) : k ≤ (b (i+1)).factorization p := by
  have hb := (h.bpos i hi.le).ne'
  have hd := (h.dpos i hi).ne'
  have hg := (h.gpos i hi).ne'
  have he := (h.bpos (i+1) hi).ne'
  have eq := congrArg (fun x : ℕ => x.factorization p) (h.den i hi)
  simp only [Nat.factorization_mul hb hd, Nat.factorization_mul hg he, Finsupp.add_apply] at eq
  have hg' : p^(g i).factorization p ∣ g i * a (i+1) :=
    dvd_mul_of_dvd_left (Nat.ordProj_dvd _ _) _
  rcases hk with h₁ | h₁
  · have h₂ := (hp.pow_dvd_iff_le_factorization hb).mpr (hc.trans h₁)
    have h₃ : p^(g i).factorization p ∣ d i := by
      apply (Nat.Coprime.of_dvd_left h₂ (h.red _ hi.le).symm).dvd_of_dvd_mul_left
      rw [h.num i hi]
      exact dvd_add h₂ hg'
    have h₄ := (hp.pow_dvd_iff_le_factorization hd).mp h₃
    omega
  · have h₂ := (hp.pow_dvd_iff_le_factorization hd).mpr (hc.trans h₁)
    have h₃ : p^(g i).factorization p ∣ b i := by
      apply (Nat.dvd_add_iff_left hg').mpr
      rw [← h.num i hi]
      exact dvd_mul_of_dvd_right h₂ _
    have h₄ := (hp.pow_dvd_iff_le_factorization hb).mp h₃
    omega

theorem Prefix.persist (h : Prefix a b d g n) (hi : i < n) (hp : p.Prime)
    (hv : (cost g n).factorization p ≤ (d i).factorization p) :
    (d i).factorization p ≤ (b n).factorization p := by
  have cost_bound : ∀ j < n, (g j).factorization p ≤ (d i).factorization p := by
    intro j hj
    apply le_trans _ hv
    unfold cost
    rw [Nat.factorization_prod_apply (fun t ht => (h.gpos t (mem_range.mp ht)).ne')]
    exact single_le_sum (f := fun t => (g t).factorization p)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
  have aux : ∀ m ≤ n, i < m → (d i).factorization p ≤ (b m).factorization p := by
    intro m hm hi'
    induction m with
    | zero => omega
    | succ m ih =>
      apply h.preserve hm hp _ (cost_bound m hm)
      by_cases hmi : i = m
      · exact Or.inr (by rw [hmi])
      · exact Or.inl (ih (by omega) (by omega))
  exact aux n le_rfl hi

/-- Full valuation at the cut. Every other source together accounts for
exactly the cancellation valuation. -/
def Sole (b d g : ℕ → ℕ) (n i p : ℕ) : Prop :=
  p ∈ (b n).primeFactors ∧
  (cost g n).factorization p < (d i).factorization p ∧
  (b n).factorization p = (d i).factorization p ∧
  (b 0).factorization p +
    (∑ j ∈ (range n).erase i, (d j).factorization p) = (cost g n).factorization p

theorem Sole.unique (hs : Sole b d g n i p) (hj : j < n) (hne : j ≠ i) :
    (d j).factorization p < (b n).factorization p := by
  obtain ⟨_, hlt, he, hsum⟩ := hs
  have hle := single_le_sum (f := fun t => (d t).factorization p)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne, mem_range.mpr hj⟩)
  omega

theorem Sole.initial (hs : Sole b d g n i p) :
    (b 0).factorization p < (b n).factorization p := by
  obtain ⟨_, hlt, he, hsum⟩ := hs
  omega

theorem Prefix.sole_of_large_power (h : Prefix a b d g n) (hi : i < n)
    (hv : (cost g n).factorization p < (d i).factorization p) : Sole b d g n i p := by
  have hp : p.Prime := by
    by_contra hnp
    rw [Nat.factorization_eq_zero_of_not_prime (d i) hnp] at hv
    omega
  have hb := (h.bpos n le_rfl).ne'
  have h₀ := (h.bpos 0 (Nat.zero_le n)).ne'
  have hd : ∀ j ∈ range n, d j ≠ 0 := fun j hj => (h.dpos _ (mem_range.mp hj)).ne'
  have eq := congrArg (fun x : ℕ => x.factorization p) h.balance
  simp only [Nat.factorization_mul hb h.cost_pos.ne',
    Nat.factorization_mul h₀ (prod_ne_zero_iff.mpr hd), Finsupp.add_apply,
    Nat.factorization_prod_apply hd] at eq
  rw [← sum_erase_add _ _ (mem_range.mpr hi)] at eq
  have he : (b n).factorization p = (d i).factorization p := by
    rcases h.envelope hp with hle | ⟨j, hj, hle⟩
    · omega
    by_cases hji : j = i
    · subst j
      exact le_antisymm hle (h.persist hi hp hv.le)
    have hsmall := single_le_sum (f := fun t => (d t).factorization p)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hji, mem_range.mpr hj⟩)
    omega
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_iff_one_le_factorization hb).mpr
    (by omega), hb⟩, hv, he, by omega⟩

variable {S T I : Finset ℕ} {x y : ℕ} {W : ℕ → Finset ℕ}

theorem part_pos (S : Finset ℕ) (x : ℕ) : 0 < part S x :=
  prod_pos (fun p _ => Nat.ordProj_pos x p)

theorem part_le (S : Finset ℕ) (hx : x ≠ 0) : part S x ≤ x := by
  let f := fun p => p ^ x.factorization p
  have he : ∏ p ∈ S ∩ x.primeFactors, f p = part S x := by
    apply prod_subset inter_subset_left
    intro p hS hp
    have hv : x.factorization p = 0 := by
      by_contra hn
      exact hp (mem_inter.mpr ⟨hS, by
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hn⟩)
    simp [f, hv]
  rw [← he]
  have hd := prod_dvd_prod_of_subset _ _ f (inter_subset_right (s₁ := S)
    (s₂ := x.primeFactors))
  unfold f at hd
  rw [← Nat.prod_primeFactors_pow_factorization hx] at hd
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd

theorem part_mono (hst : S ⊆ T) (x : ℕ) : part S x ≤ part T x :=
  prod_le_prod_of_subset_of_one_le hst (fun _ _ => Nat.zero_le _)
    (fun p _ _ => Nat.ordProj_pos x p)

theorem part_lt_witness (h : part S x < part S y) :
    ∃ p ∈ S, x.factorization p < y.factorization p := by
  by_contra! hh
  refine h.not_ge (prod_le_prod (fun _ _ => Nat.zero_le _) ?_)
  intro p hp
  by_cases hprime : p.Prime
  · exact Nat.pow_le_pow_right hprime.pos (hh p hp)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hprime]

/-- Every label above its own support budget supplies a full prime power
of the cut denominator uniquely. -/
theorem Prefix.unique_source (h : Prefix a b d g n) (hi : i < n)
    (hpart : part S (cost g n) < part S (d i)) : ∃ p ∈ S, Sole b d g n i p := by
  obtain ⟨p, hp, hv⟩ := part_lt_witness hpart
  exact ⟨p, hp, h.sole_of_large_power hi hv⟩

/-- The sets of primes may vary with the index. For any group I of qualifying
indices, the union of eligible primes at the cut has at least |I| elements. -/
theorem Prefix.moving_count (h : Prefix a b d g n)
    (hi : ∀ i ∈ I, i < n)
    (hpart : ∀ i ∈ I, part (W i) (cost g n) < part (W i) (d i)) :
    I.card ≤ ((I.biUnion W) ∩ (b n).primeFactors).card := by
  have aux : ∀ i ∈ I, ∃ p, p ∈ W i ∧ Sole b d g n i p :=
    fun i hI => h.unique_source (hi i hI) (hpart i hI)
  choose! f hf using aux
  apply card_le_card_of_injOn f
  · intro i hI
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, hI, (hf i hI).1⟩, (hf i hI).2.1⟩
  intro i hI j hJ he
  by_contra hne
  have s := (hf i hI).2.unique (hi j hJ) (Ne.symm hne)
  rw [he, (hf j hJ).2.2.2.1] at s
  exact (lt_irrefl _ s)

/-- Exact count with fixed support, including the intersection with the
prime factors present at the cut. -/
theorem Prefix.source_count (h : Prefix a b d g n) (S : Finset ℕ) :
    ((range n).filter fun i => part S (cost g n) < part S (d i)).card ≤
      (S ∩ (b n).primeFactors).card := by
  let I := (range n).filter fun i => part S (cost g n) < part S (d i)
  have hm := h.moving_count (W := fun _ => S) (I := I)
    (fun _ hI => mem_range.mp (mem_filter.mp hI).1) (fun _ hI => (mem_filter.mp hI).2)
  apply hm.trans
  apply card_le_card
  intro p hp
  obtain ⟨h₁, h₂⟩ := mem_inter.mp hp
  obtain ⟨_, _, h₃⟩ := mem_biUnion.mp h₁
  exact mem_inter.mpr ⟨h₃, h₂⟩

end OddGreedy.Source

#print axioms OddGreedy.Source.Prefix.balance
#print axioms OddGreedy.Source.Prefix.budget
#print axioms OddGreedy.Source.Prefix.envelope
#print axioms OddGreedy.Source.Prefix.persist
#print axioms OddGreedy.Source.Prefix.sole_of_large_power
#print axioms OddGreedy.Source.Sole.unique
#print axioms OddGreedy.Source.Sole.initial
#print axioms OddGreedy.Source.Prefix.unique_source
#print axioms OddGreedy.Source.Prefix.moving_count
#print axioms OddGreedy.Source.Prefix.source_count
