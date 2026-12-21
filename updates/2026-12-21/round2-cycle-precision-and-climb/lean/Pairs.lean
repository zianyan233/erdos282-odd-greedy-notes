import Count

/-!
# Consecutive prime powers and low returns
-/

namespace OddGreedy.PowerTest.Signal
open OddAudit OddSynthesis Burn Pressure Finset
set_option maxHeartbeats 3000000

def LowLoss (a b : ℕ → ℕ) :=
  ∀ N : ℕ, ∃ i ≥ N, ∃ r ≥ N, r.Prime ∧
    (b (i+1)).factorization r < (b i).factorization r ∧ a (i+1) < 16

def NoLow (a b : ℕ → ℕ) (N : ℕ) :=
  ∀ i ≥ N, ∀ r ≥ N, r.Prime →
    (b (i+1)).factorization r < (b i).factorization r → 16 ≤ a (i+1)

variable {a b d g : ℕ → ℕ} {p q r k n i j l m N K : ℕ}

lemma single_power {D : ℕ} (hD : 1 < D) (small : D.primeFactors.card < 2) :
    ∃ q, q.Prime ∧ q ∣ D ∧ D = q^D.factorization q := by
  have size := card_pos.mpr (Nat.nonempty_primeFactors.mpr hD)
  obtain ⟨q,hq⟩ := card_eq_one.mp (show D.primeFactors.card = 1 by omega)
  have mem : q ∈ D.primeFactors := hq.symm ▸ mem_singleton_self _
  obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp mem
  have hf : ∏ r ∈ D.primeFactors, r^D.factorization r = D := by
    simpa only [Finsupp.prod,Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self nz
  rw [hq,prod_singleton] at hf
  exact ⟨q,pr,dv,hf.symm⟩

/-- A whole prime power survives below the barrier if there are
no losses of valuation landing below 16. -/
lemma carry_until (h : Trace a b d g) (safe : NoLow a b N) (hn : N ≤ n)
    (hq : q.Prime) (bq : N ≤ q) (start : q^k ∣ b n)
    (time : n ≤ j) (high : ∀ i, n ≤ i → i < j → a i < 8*q^(k+1)) :
    q^k ∣ b j := by
  induction j, time using Nat.le_induction with
  | base => exact start
  | succ j hj ih =>
    have now := ih (fun i hi hi' => high _ hi (by omega))
    by_contra gone
    have bv := (hq.pow_dvd_iff_le_factorization ((h.apos j).trans (h.proper j)).ne').mp now
    have av := mt (hq.pow_dvd_iff_le_factorization
      ((h.apos (j+1)).trans (h.proper (j+1))).ne').mpr gone
    have low := safe j (by omega) q bq hq (by omega)
    have le := Nat.mul_le_mul_left (g j) low
    have fee := (h.step j).gap
    have top := high j hj (Nat.lt_succ_self j)
    exact gone (carry_power h hq (Or.inl now) (by omega))

lemma pair_barrier (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (hu : ¬ ∃ M, ∀ j, a j ≤ M) (safe : NoLow a b N) (hn : N ≤ n)
    (hq : q.Prime) (hr : r.Prime) (bq : N+4 ≤ q) (br : N+4 ≤ r)
    (lt : q < r) {e f : ℕ} (dq : q^e ∣ b n) (dr : r^f ∣ b n)
    (eq : 0 < e) (fr : 0 < f) (cap : a n ≤ q*r)
    (uq : r ≤ 2*q^e) (ur : q ≤ 2*r^f) : False := by
  obtain ⟨T,nt,high⟩ := growth_of_unbounded hu n (a n+3*q*r)
  have nz := ((h.apos n).trans (h.proper n)).ne'
  obtain ⟨t,nt',_,missing,bound⟩ := barrier h (fun i _ _ => rise i) nt high
    (Nat.mem_primeFactors.mpr ⟨hq,(dvd_pow_self q eq.ne').trans dq,nz⟩)
    (Nat.mem_primeFactors.mpr ⟨hr,(dvd_pow_self r fr.ne').trans dr,nz⟩) (by omega) lt
  rcases missing with left | right
  · apply left
    apply dvd_trans (dvd_pow_self q eq.ne')
    apply carry_until h safe hn hq (by omega) dq nt'
    intro i hi ht
    rw [pow_succ]
    nlinarith only [bound i hi ht,cap,Nat.mul_le_mul_left q uq]
  · apply right
    apply dvd_trans (dvd_pow_self r fr.ne')
    apply carry_until h safe hn hr (by omega) dr nt'
    intro i hi ht
    rw [pow_succ]
    nlinarith only [bound i hi ht,cap,Nat.mul_le_mul_left r ur]

/-- On the high interval the next choice is at most four times
the square of the current one, and does not decrease. -/
lemma pair_size (h : Trace a b d g) (blk : Band a b d g p l m)
    (big : 300 ≤ p) (li : l ≤ i) (im : i+1 < m) :
    d i ≤ d (i+1) ∧ d (i+1) ≤ 4*(d i)^2 := by
  have h₁ := blk.level i li (by omega)
  have h₂ := blk.level (i+1) (by omega) im.le
  have pp : 300*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p big
  have le : a i ≤ 2*a (i+1) := by omega
  have e := (h.step i).eq
  have f := (h.step (i+1)).eq
  have small : b i ≤ a i * d i := by omega
  have prod := multiply h (blk.one i li (by omega))
  constructor
  · apply le_of_mul_le_mul_left _ (h.apos (i+1))
    have lt : a (i+1) < b i := by
      rw [blk.one i li (by omega),one_mul] at e
      have odd := Nat.odd_iff.mp (h.step i).on'
      have : 3 ≤ d i := by have := h.dlarge i; omega
      have h3 := Nat.mul_le_mul_left (a i) this
      have : 4*a (i+1) ≤ 5*a i := by omega
      omega
    exact (Nat.mul_le_mul_right _ lt.le).trans (by omega)
  apply le_of_mul_le_mul_left _ (h.apos (i+1))
  have gap := (h.step (i+1)).gap
  have sqd : 1 ≤ d i^2 := Nat.one_le_pow _ _ (by have := h.dlarge i; omega)
  nlinarith only [f,gap,prod,Nat.mul_le_mul_right (d i) small,
    Nat.mul_le_mul_right (d i^2) le,Nat.mul_le_mul_left (a (i+1)) sqd]

/-- If both choices have just one prime divisor, the latter
choice is prime. The CRT barrier is used with their full powers. -/
theorem adjacent (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (hu : ¬ ∃ M, ∀ j, a j ≤ M) (safe : NoLow a b N)
    (blk : Band a b d g p l m) (sp : Spaced a d p l m K)
    (lp : N+300 ≤ p) (late : N ≤ l) (li : l ≤ i) (im : i+1 < m)
    (s₁ : (d i).primeFactors.card < 2) (s₂ : (d (i+1)).primeFactors.card < 2) :
    (d (i+1)).Prime := by
  obtain ⟨q,hq,dq,eq⟩ := single_power (h.dlarge i) s₁
  obtain ⟨r,hr,dr,er⟩ := single_power (h.dlarge (i+1)) s₂
  have pq := (sp.2 i li (by omega) q hq dq).1
  have pr := (sp.2 (i+1) (by omega) im r hr dr).1
  have ne := Burn.different h blk.one li (Nat.lt_succ_self i) im hq dq dr
  have ht := pair_size h blk (by omega) li im
  have e := (hq.dvd_iff_one_le_factorization (by have := h.dlarge i; omega : d i ≠ 0)).mp dq
  have f := (hr.dvd_iff_one_le_factorization
    (by have := h.dlarge (i+1); omega : d (i+1) ≠ 0)).mp dr
  by_contra composite
  have two : 2 ≤ (d (i+1)).factorization r := by
    by_contra! small
    have he := er
    rw [show (d (i+1)).factorization r = 1 by omega,pow_one] at he
    exact composite (he.symm ▸ hr)
  have dvq : q^(d i).factorization q ∣ b (i+2) :=
    (Nat.ordProj_dvd _ _).trans (by
      rw [multiply h (blk.one (i+1) (by omega) im),multiply h (blk.one i li (by omega))]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have dvr : r^(d (i+1)).factorization r ∣ b (i+2) :=
    (Nat.ordProj_dvd _ _).trans (by
      rw [multiply h (blk.one (i+1) (by omega) im)]
      exact dvd_mul_left _ _)
  have cap : a (i+2) ≤ q*r := by
    have := (blk.level (i+2) (by omega) im).2
    have pp : 300*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p (by omega)
    exact (show a (i+2) ≤ p^2 by omega).trans (by rw [sq]; exact Nat.mul_le_mul pq.le pr.le)
  have uq : r ≤ 2*q^(d i).factorization q := by
    rw [← eq]
    have le := (Nat.pow_le_pow_right hr.pos two).trans er.ge
    by_contra! bad
    nlinarith only [le,ht.2,Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)]
  have ur : q ≤ 2*r^(d (i+1)).factorization r := by
    rw [← er]
    have := Nat.le_of_dvd (show 0 < d i by have := h.dlarge i; omega) dq
    omega
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact pair_barrier h rise hu safe (by omega : N ≤ i+2) hq hr (by omega)
      (by omega) lt dvq dvr e f cap uq ur
  · rw [mul_comm] at cap
    exact pair_barrier h rise hu safe (by omega : N ≤ i+2) hr hq (by omega)
      (by omega) lt dvr dvq f e cap ur uq

def composites (d : ℕ → ℕ) (l m : ℕ) :=
  (Ico l m).filter fun i => ¬ (d i).Prime

theorem composite_bound (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (hu : ¬ ∃ M, ∀ j, a j ≤ M) (safe : NoLow a b N)
    (blk : Band a b d g p l m) (sp : Spaced a d p l m K)
    (lp : N+300 ≤ p) (late : N ≤ l)
    {t : ℕ} (sz : (splitsOn d l m).card ≤ 4*t+2) : (composites d l m).card ≤ 8*t+5 := by
  let S := splitsOn d l m
  have sub : composites d l m ⊆ insert l (S ∪ S.image (· + 1)) := by
    intro i hi
    obtain ⟨mem,bad⟩ := mem_filter.mp hi
    obtain ⟨lo,up⟩ := mem_Ico.mp mem
    apply mem_insert.mpr
    rcases eq_or_lt_of_le lo with eq|lt
    · exact Or.inl eq.symm
    right
    apply mem_union.mpr
    by_cases h₁ : 2 ≤ (d i).primeFactors.card
    · exact Or.inl (mem_filter.mpr ⟨mem,h₁⟩)
    have e : i-1+1=i := by omega
    by_cases h₂ : 2 ≤ (d (i-1)).primeFactors.card
    · exact Or.inr (mem_image.mpr ⟨i-1,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,h₂⟩,e⟩)
    have hn := adjacent (i := i-1) h rise hu safe blk sp lp late (by omega) (by omega)
      (by omega) (by rw [e]; omega)
    rw [e] at hn
    exact False.elim (bad hn)
  have cnt := (card_le_card sub).trans (card_insert_le _ _)
  have cnt' := (card_union_le S (S.image (· + 1))).trans (Nat.add_le_add_left card_image_le _)
  change S.card ≤ 4*t+2 at sz
  omega

end OddGreedy.PowerTest.Signal
