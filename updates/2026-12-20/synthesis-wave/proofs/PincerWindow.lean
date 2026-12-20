import Pincer
import R3Window

/-!
# Frequency of failures of the local three-prime test

The high part uses a rank that drops in at most three passing transitions.
The low part uses a finite implication of the original kernel certificate.
A passing transition is two successive steps, starting at an odd numerator.
-/

open OddGreedy.Forced OddGreedy.R3 Filter Erdos282 Finset
namespace OddGreedy.Source.Pincer

/-- Conditions on one transition from an odd numerator to the next. -/
def Pass (a c e : ℕ) : Prop := Rise a c ∧ Rise c e ∧ Sparse a c e

def level (a : ℕ) := Nat.log 4 (2*a^2)
def rank (a : ℕ) := level a - 3

private lemma low_rank {a : ℕ} (h : a ≤ 11) : rank a = 0 := by
  by_cases ha : a = 0
  · subst a; decide
  have hl : level a < 4 :=
    Nat.log_lt_of_lt_pow (by positivity) (by nlinarith [Nat.pow_le_pow_left h 2])
  unfold rank
  omega

private lemma high_rank {a : ℕ} (h : 11 < a) : 0 < rank a := by
  have hl : 4 ≤ level a :=
    Nat.le_log_of_pow_le (by decide) (by nlinarith [Nat.pow_le_pow_left (show 12 ≤ a by omega) 2])
  unfold rank
  omega

private lemma quad_level {a e : ℕ} {r : ℕ} (h : 2*e^2 ≤ 4^r*(2*a^2)) :
    rank e ≤ rank a + r := by
  by_cases he : e = 0
  · rw [low_rank (by omega : e ≤ 11)]; omega
  have hr : 4^level e ≤ 2*e^2 := Nat.pow_log_le_self _ (by positivity)
  have upper : 2*a^2 < 4^(level a + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hl : 4^level e < 4^(level a+r+1) := by
    rw [show level a + r + 1 = r + (level a + 1) by omega,pow_add]
    exact lt_of_le_of_lt (hr.trans h) (Nat.mul_lt_mul_of_pos_left upper (by positivity))
  have := (Nat.pow_lt_pow_iff_right (show 1 < 4 by decide)).mp hl
  unfold rank
  omega

private lemma rank_drop {a e : ℕ} (ha : 11 < a) (he : 11 < e)
    (h : 2*e < a) : rank e < rank a := by
  have hr : 4^level e ≤ 2*e^2 := Nat.pow_log_le_self _ (by positivity)
  have hl : level e + 1 ≤ level a := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_succ]
    nlinarith only [hr,Nat.pow_le_pow_left h.le 2]
  have hh := high_rank ha
  unfold rank at *
  omega

private lemma levels_at_dyadic {a c e k : ℕ} (hc : c = 2^k)
    (he : 0 < e) (r : c^2 < 2*a^2) (s : e^2 < 2*c^2) :
    level e ≤ k ∧ k ≤ level a := by
  have h4 : c^2 = 4^k := by
    rw [hc,← pow_mul,mul_comm k,pow_mul,show (2:ℕ)^2 = 4 by decide]
  refine ⟨?_,Nat.le_log_of_pow_le (by decide) (by rw [← h4]; exact r.le)⟩
  have hl : level e < k+1 := by
    apply Nat.log_lt_of_lt_pow (by positivity)
    rw [pow_succ 4 k,← h4]
    nlinarith only [s]
  omega

private lemma regular {a c e : ℕ} (H : Pair a c e) (ha : 2 ≤ a) (hc : 2 ≤ c)
    (he : 2 ≤ e) (oa : Odd a) (ev : Even c) (oe : Odd e) (ok : Pass a c e) :
    rank e ≤ rank a := by
  rcases le_or_gt a 11 with la|ha'
  · rw [low_rank (small_next H ha hc he oa ev oe ok.1 ok.2.1 ok.2.2 la)]
    exact Nat.zero_le _
  rcases le_or_gt e 11 with le|he'
  · rw [low_rank le]; exact Nat.zero_le _
  rcases le_or_gt a (2*e) with h|h
  · obtain ⟨⟨k,hk⟩,r,s⟩ := center H ha' hc he' oa ev oe ok.1 ok.2.1 ok.2.2 h
    obtain ⟨l,u⟩ := levels_at_dyadic hk (by omega) r s
    unfold rank
    omega
  · exact (rank_drop ha' he' h).le

private lemma fixed_level {a c e : ℕ} (H : Pair a c e) (ha : 11 < a) (hc : 2 ≤ c)
    (oa : Odd a) (ev : Even c) (oe : Odd e) (ok : Pass a c e) (st : rank a = rank e) :
    11 < e ∧ c = 2^level a ∧ level a = level e ∧ c^2 < 2*a^2 ∧ e^2 < 2*c^2 := by
  have ht := high_rank ha
  have he : 11 < e := by
    by_contra! hl
    rw [low_rank hl] at st
    omega
  have h : a ≤ 2*e := by
    by_contra! hh
    have := rank_drop ha he hh
    omega
  obtain ⟨⟨k,hk⟩,r,s⟩ := center H ha hc he oa ev oe ok.1 ok.2.1 ok.2.2 h
  obtain ⟨l,u⟩ := levels_at_dyadic hk (by omega) r s
  unfold rank at st ht
  exact ⟨he,by rw [hk,show k = level a by omega],by omega,r,s⟩

/-- Positive tail with no upper bound on the numerator. -/
structure Chain (u v d g : ℕ → ℕ) : Prop where
  lo : ∀ i, 2 ≤ u i
  step : ∀ i, Step (u i) (v i) (u (i+1)) (v (i+1)) (d i) (g i)

namespace Chain
variable {u v d g : ℕ → ℕ} {i : ℕ} (h : Chain u v d g)
include h

lemma pair (i : ℕ) : Pair (u i) (u (i+1)) (u (i+2)) :=
  pair_of_steps (h.step i) (h.step (i+1))

lemma parity (i : ℕ) : (u i + u (i+1)) % 2 = 1 := by
  have s := h.step i
  have he := congrArg (fun z => z%2) s.eq
  simp only [Nat.mul_mod,Nat.add_mod,Nat.mod_mod,Nat.odd_iff.mp s.on',
    Nat.odd_iff.mp s.odd.1,Nat.odd_iff.mp s.ob,one_mul,mul_one] at he
  omega

lemma after (ho : Odd (u i)) : Even (u (i+1)) ∧ Odd (u (i+2)) := by
  rw [Nat.odd_iff] at ho
  rw [Nat.even_iff,Nat.odd_iff]
  have hp := h.parity i
  have hq : (u (i+1) + u (i+2)) % 2 = 1 := h.parity (i+1)
  omega

lemma shiftOdd (ho : Odd (u i)) (r : ℕ) : Odd (u (i+2*r)) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [show i+2*(r+1) = i+2*r+2 by omega]
    exact (h.after ih).2

lemma monotone (ho : Odd (u i)) (ok : Pass (u i) (u (i+1)) (u (i+2))) :
    rank (u (i+2)) ≤ rank (u i) :=
  regular (h.pair i) (h.lo _) (h.lo _) (h.lo _) ho (h.after ho).1 (h.after ho).2 ok

lemma three (ho : Odd (u i)) (ha : 11 < u i)
    (p₀ : Pass (u i) (u (i+1)) (u (i+2)))
    (p₂ : Pass (u (i+2)) (u (i+3)) (u (i+4)))
    (p₄ : Pass (u (i+4)) (u (i+5)) (u (i+6))) :
    rank (u (i+6)) < rank (u i) := by
  obtain ⟨e1,o2⟩ := h.after ho
  obtain ⟨e3,o4⟩ := h.after o2
  obtain ⟨e5,o6⟩ := h.after o4
  have s1 := h.monotone ho p₀
  have s3 : rank (u (i+4)) ≤ rank (u (i+2)) := h.monotone o2 p₂
  have s5 : rank (u (i+6)) ≤ rank (u (i+4)) := h.monotone o4 p₄
  by_contra! hn
  obtain ⟨a2,d1,t1,_,r1⟩ := fixed_level (h.pair i) ha (h.lo _) ho e1 o2 p₀ (by omega)
  obtain ⟨a4,d3,t3,l3,r3⟩ := fixed_level (h.pair (i+2)) a2 (h.lo _) o2 e3 o4 p₂ (by change rank (u (i+2)) = rank (u (i+4)); omega)
  obtain ⟨_,d5,_,l5,_⟩ := fixed_level (h.pair (i+4)) a4 (h.lo _) o4 e5 o6 p₄ (by change rank (u (i+4)) = rank (u (i+6)); omega)
  have q1 := h.pair (i+1)
  have q2 := h.pair (i+2)
  have q3 := h.pair (i+3)
  have eq3 : u (i+3) = u (i+1) := by rw [d3,d1,t1]
  have eq5 : u (i+5) = u (i+1) := by rw [d5,d1,t1,t3]
  rw [eq3] at q1 q2 q3 e3 l3 r3
  rw [eq5] at q3 l5
  have c2 := q1.equal_even (h.lo _) (h.lo _) o2 (tight l3) (tight r1)
  have c4 := q3.equal_even (h.lo _) (h.lo _) o4 (tight l5) (tight r3)
  have c24 := q2.even_middle (h.lo _) (h.lo _) (h.lo _) e3 (tight r1) (tight l5)
  change u (i+2) % 4 = 1 at c2
  change u (i+4) % 4 = 1 at c4
  change (u (i+2) + u (i+4)) % 4 = 0 at c24
  omega

/-- Finite version of the certificate implication in Run.hit. -/
private lemma hit {W : Box} {k t : ℕ} (hs : Supports W (v (t+1)))
    (hk : checked k (u t) (u (t+1)) W = true)
    (hu : ∀ j, t < j → j ≤ t+k+1 → u j < 17) :
    ∃ j, j + 6 = k ∧ nextNum (u (t+j)) (u (t+j+1)) = u (t+j+2) := by
  induction k generalizing t W with
  | zero => simp [checked] at hk
  | succ k ih =>
    have ht := h.step (t+1)
    rcases ht.continueRun hs (hu _ (by omega) (by omega))
      (h.lo _) (hu _ (by omega) (by omega)) hk with ⟨rfl,h₁,_⟩|he
    · exact ⟨0,rfl,h₁⟩
    obtain ⟨j,hj,h₁⟩ := ih (ht.transport hs) he (fun a h1 h2 => hu a (by omega) (by omega))
    exact ⟨j+1,by omega,by rw [show t+(j+1) = t+1+j by omega]; exact h₁⟩

/-- Ten passing transitions cannot start at an odd numerator at most eleven.
The only triples surviving the rule contain either thirteen or sixteen. -/
lemma ten (ho : Odd (u i)) (hl : u i ≤ 11)
    (ok : ∀ j < 10, Pass (u (i+2*j)) (u (i+2*j+1)) (u (i+2*j+2))) : False := by
  have low (j) (hj : j ≤ 10) : u (i+2*j) ≤ 11 := by
    induction j with
    | zero => simpa
    | succ j ih =>
      have op := h.shiftOdd ho j
      have p := ok j (by omega)
      rw [show i+2*(j+1) = i+2*j+2 by omega]
      exact small_next (h.pair _) (h.lo _) (h.lo _) (h.lo _) op (h.after op).1
        (h.after op).2 p.1 p.2.1 p.2.2 (ih (by omega))
  have avoid (k) (hk : i ≤ k) (hu : k ≤ i+20) : u k ≤ 15 ∧ u k ≠ 13 := by
    let j := (k-i)/2
    have hj : j ≤ 10 := by unfold j; omega
    have b := low j hj
    rcases (show k = i+2*j ∨ k = i+2*j+1 by unfold j; omega) with he|he
    · rw [he]; omega
    · rw [he]
      have eo := Nat.even_iff.mp (h.after (h.shiftOdd ho j)).1
      exact ⟨small (ok j (by omega)).1 b,by omega⟩
  have hc : checked 19 (u i) (u (i+1)) start = true :=
    Certificate.valid (show u (i+1) < 17 by have := avoid (i+1) (by omega) (by omega); omega)
  obtain ⟨j,hj,he⟩ := h.hit (initial _) hc (by
    intro k h1 h2
    have := avoid k (by omega) (by omega)
    omega)
  have x1 := avoid (i+j) (by omega) (by omega)
  have x2 := avoid (i+j+1) (by omega) (by omega)
  have x3 := avoid (i+j+2) (by omega) (by omega)
  have x4 := h.lo (i+j+2)
  unfold nextNum at he
  split at he <;> omega


lemma up_two (j : ℕ) : rank (u (j+2)) ≤ rank (u j) + 2 := by
  have h1 := (h.step j).gap
  have h2 := (h.step (j+1)).gap
  have a1 := Nat.odd_iff.mp (h.step j).odd.1
  have a2 := Nat.odd_iff.mp (h.step (j+1)).odd.1
  have u1 := Nat.le_mul_of_pos_left (u (j+1)) (show 0 < g j by omega)
  have u2 := Nat.le_mul_of_pos_left (u (j+1+1)) (show 0 < g (j+1) by omega)
  have hx : u (j+1+1) ≤ 4*u j := by omega
  apply quad_level
  nlinarith only [Nat.pow_le_pow_left (show u (j+2) ≤ 4*u j from hx) 2]

omit h in
lemma up_one {a c e : ℕ} (r : Rise a c) (s : Rise c e) :
    rank e ≤ rank a + 1 := by
  rcases le_or_gt a 11 with la|ha
  · have hc := small r la
    have hl : e ≤ 21 := by
      rcases s with s|s
      · omega
      · nlinarith [Nat.pow_le_pow_left hc 2]
    by_cases he : e = 0
    · rw [low_rank (by omega : e ≤ 11)]; omega
    have hle : level e < 5 :=
      Nat.log_lt_of_lt_pow (by positivity) (by nlinarith [Nat.pow_le_pow_left hl 2])
    unfold rank
    omega
  rcases le_or_gt e 11 with le|he
  · rw [low_rank le]; omega
  have hc : 8 ≤ c := by
    rcases s with s|s
    · omega
    · nlinarith
  apply quad_level
  rcases r with r|r <;> rcases s with s|s <;> nlinarith

/-- Any nondecreasing integer count that pays for each failing transition
grows linearly. Its units need not be placed at a fixed edge of a pair. -/
theorem count {D : ℕ} (F : ℕ → ℕ) (mono : Monotone F) (n : ℕ)
    (ho : Odd (u i))
    (wide : ∀ j, i ≤ j → j+2 ≤ i+2*n → Odd (u j) → rank (u (j+2)) ≤ rank (u j) + D)
    (free : ∀ j, i ≤ j → j+2 ≤ i+2*n → Odd (u j) → F (j+2) = F j →
      Pass (u j) (u (j+1)) (u (j+2))) :
    n + (10+3*D)*F i ≤ (10+3*D)*F (i+2*n) + 3*rank (u i) + 9 := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases hn : n ≤ 9
    · have := Nat.mul_le_mul_left (10+3*D) (mono (show i ≤ i+2*n by omega))
      omega
    have advance (r) (hr : 0 < r) (hb : r ≤ n) :
        (n-r) + (10+3*D)*F (i+2*r) ≤
          (10+3*D)*F (i+2*n) + 3*rank (u (i+2*r)) + 9 := by
      have hi := ih (n-r) (by omega) (h.shiftOdd ho r)
        (fun j l u o => wide j (by omega) (by omega) o)
        (fun j l u o => free j (by omega) (by omega) o)
      rw [show i+2*r+2*(n-r) = i+2*n by omega] at hi
      exact hi
    have passes (r) (hr : r < 10) (hv : F (i+2*r+2) ≤ F i) :
        Pass (u (i+2*r)) (u (i+2*r+1)) (u (i+2*r+2)) :=
      free _ (by omega) (by omega) (h.shiftOdd ho r)
        (le_antisymm (hv.trans (mono (by omega))) (mono (by omega)))
    by_cases costed : ∃ r < 10, F i < F (i+2*r+2)
    · let t := Nat.find costed
      have ht : t < 10 ∧ F i < F (i+2*t+2) := Nat.find_spec costed
      have same (j) (hj : j < t) : F (i+2*j+2) ≤ F i := by
        by_contra! hv
        exact Nat.find_min costed hj ⟨by omega,hv⟩
      have flat (j) (hj : j ≤ t) : rank (u (i+2*j)) ≤ rank (u i) := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [show i+2*(j+1) = i+2*j+2 by omega]
          exact (h.monotone (h.shiftOdd ho j) (passes j (by omega) (same j hj))).trans
            (ih (by omega))
      have hv := wide _ (by omega) (by omega) (h.shiftOdd ho t)
      have ht' := flat t le_rfl
      have hi := advance (t+1) (by omega) (by omega)
      rw [show i+2*(t+1) = i+2*t+2 by omega] at hi
      have hc := Nat.mul_le_mul_left (10+3*D) ht.2
      rw [Nat.mul_succ] at hc
      omega
    · have ok (j) (hj : j < 10) := passes j hj (le_of_not_gt (fun hc => costed ⟨j,hj,hc⟩))
      have high : 11 < u i := by
        by_contra! hl
        exact h.ten ho hl ok
      have hs := h.three ho high (ok 0 (by decide)) (ok 1 (by decide)) (ok 2 (by decide))
      have hi := advance 3 (by omega) (by omega)
      have hc := Nat.mul_le_mul_left (10+3*D) (mono (show i ≤ i+6 by omega))
      change (n-3) + (10+3*D)*F (i+6) ≤
          (10+3*D)*F (i+2*n) + 3*rank (u (i+6)) + 9 at hi
      omega


/-- Removing the parity alignment costs at most two indices. -/
theorem full_count {D : ℕ} (F : ℕ → ℕ) (mono : Monotone F) (n : ℕ)
    (wide : ∀ j, j+2 ≤ n → Odd (u j) → rank (u (j+2)) ≤ rank (u j) + D)
    (free : ∀ j, j+2 ≤ n → Odd (u j) → F (j+2) = F j →
      Pass (u j) (u (j+1)) (u (j+2))) :
    n ≤ 2*(10+3*D)*F n + 6*(rank (u 0)+rank (u 1)) + 20 := by
  by_cases hn : n = 0
  · rw [hn]; exact Nat.zero_le _
  obtain ⟨j,hj,ho⟩ : ∃ j ≤ 1, Odd (u j) := by
    have hp := h.parity 0
    by_cases ht : Odd (u 0)
    · exact ⟨0,by omega,ht⟩
    rw [Nat.odd_iff] at ht
    change (u 0+u 1)%2 = 1 at hp
    exact ⟨1,le_rfl,Nat.odd_iff.mpr (by omega)⟩
  let m := (n-j)/2
  have hm : j+2*m ≤ n ∧ n ≤ 2*m+2 := by unfold m; omega
  have hc := h.count F mono m ho (D := D) (fun k _ hk => wide k (by omega))
    (fun k _ hk => free k (by omega))
  have ht := Nat.mul_le_mul_left (10+3*D) (mono hm.1)
  have hr : rank (u j) ≤ rank (u 0)+rank (u 1) := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> omega
  rw [mul_assoc 2 (10+3*D)]
  omega

end Chain

noncomputable def faults (u : ℕ → ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter fun i => Odd (u i) ∧ ¬ Pass (u i) (u (i+1)) (u (i+2))

variable {u v d g : ℕ → ℕ} {x : ℚ} {n : ℕ}

/-- At least one transition out of sixteen fails, up to an initial error.
Here n counts single steps, and only odd starting indices by numerator
parity contribute to the left-to-right count. -/
theorem Chain.fault_count (h : Chain u v d g) (n : ℕ) :
    n ≤ 32 * (faults u n).card + 6*(rank (u 0)+rank (u 1)) + 20 := by
  classical
  have mono : Monotone (faults u) := fun i j hij =>
    filter_subset_filter _ (range_mono hij)
  apply h.full_count (D := 2) (fun k => (faults u k).card)
    (fun _ _ hij => card_le_card (mono hij)) n (fun j _ _ => h.up_two j)
  intro i _ ho he
  by_contra hn
  have mem : i ∈ faults u (i+2) := mem_filter.mpr ⟨mem_range.mpr (by omega),ho,hn⟩
  have eq := eq_of_subset_of_card_le (mono (show i ≤ i+2 by omega)) he.le
  rw [← eq] at mem
  exact lt_irrefl _ (mem_range.mp (mem_filter.mp mem).1)

theorem chain_of_failure (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0)) :
    ∃ d g, Chain (A x) (B x) d g := by
  obtain ⟨d,g,h⟩ := OddAudit.upstream hx ho bad (show 6 ≤ 8 by decide)
  exact ⟨d,g,h.two,h.step⟩

theorem terminate_of_few_faults (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (test : 32 * (faults (A x) n).card + 6*(rank (A x 0)+rank (A x 1)) + 20 < n) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨d,g,h⟩ := chain_of_failure hx ho bad
  exact test.not_ge (h.fault_count n)

end OddGreedy.Source.Pincer

#print axioms OddGreedy.Source.Pincer.Chain.ten
#print axioms OddGreedy.Source.Pincer.Chain.count
#print axioms OddGreedy.Source.Pincer.Chain.full_count
#print axioms OddGreedy.Source.Pincer.Chain.fault_count
#print axioms OddGreedy.Source.Pincer.terminate_of_few_faults
