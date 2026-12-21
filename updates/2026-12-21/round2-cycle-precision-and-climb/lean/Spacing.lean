import Climb

/-!
# A cubic loss or a quadratic gap in the prime support

The loss is observed on the reduced denominators of the original
trajectory. The gap simultaneously tests all the prime factors of
all the choices on an interval.
-/

namespace OddGreedy.PowerTest.Signal
open OddAudit OddSynthesis Burn Pressure Finset

set_option maxHeartbeats 2400000
variable {a b d g : ℕ → ℕ} {p q n l m N C : ℕ}

/-- The endpoint loss test is imposed only at disappearances of
sufficiently large primes, and only after the indicated cutoff. -/
def FloorAt (a b : ℕ → ℕ) (N C : ℕ) :=
  ∀ i ≥ N, ∀ r ≥ N, r.Prime → r ∣ b i → ¬ r ∣ b (i+1) → a i ≤ C*a (i+1)^3

def gapK (C : ℕ) := 403*(8*C+1)

lemma price_gap {x y : ℕ} (hx : 0 < x) (upper : x < 403*p*q)
    (price : p^2*y < 2*x) (floor' : x ≤ C*y^3) : p^2 < gapK C*q := by
  have hc : 0 < C := Nat.pos_of_ne_zero fun h => by simp [h] at floor'; omega
  have h₁ : (p^2)^3*x < 8*C*x^2*x := by
    calc
      _ ≤ (p^2)^3*(C*y^3) := Nat.mul_le_mul_left _ floor'
      _ = C*(p^2*y)^3 := by ring
      _ < C*(2*x)^3 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left price (by decide)) hc
      _ = _ := by ring
  have h₂ := lt_of_mul_lt_mul_right h₁ (Nat.zero_le x)
  have hk : 8*C ≤ (8*C+1)^2 := by nlinarith
  have h₃ : (p^2)^2 * p^2 < (gapK C*q)^2 * p^2 := by
    calc
      _ = (p^2)^3 := by ring
      _ < 8*C*x^2 := h₂
      _ ≤ (8*C+1)^2*(403*p*q)^2 := Nat.mul_le_mul hk (Nat.pow_le_pow_left upper.le 2)
      _ = _ := by unfold gapK; ring
  have h₄ := lt_of_mul_lt_mul_right h₃ (Nat.zero_le _)
  exact lt_of_not_ge fun e => h₄.not_ge (Nat.pow_le_pow_left e 2)

/-- Two primes present at a common cut force a quadratic gap if
the first loss of one of them obeys the cubic floor. -/
theorem square_gap (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (hu : ¬ ∃ M, ∀ j, a j ≤ M) (hf : FloorAt a b N C)
    (hn : N ≤ n) (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (big : N+5 ≤ p) (dp : p ∣ b n) (dq : q ∣ b n) (cut : a n ≤ 400*p^2) :
    p^2 < gapK C*q := by
  obtain ⟨T,nt,high⟩ := growth_of_unbounded hu n (a n+3*b n)
  have mem (r : ℕ) (hr : r ∈ ({p,q} : Finset ℕ)) : r ∈ (b n).primeFactors ∧ p ≤ r := by
    have nz := ((h.apos n).trans (h.proper n)).ne'
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact ⟨Nat.mem_primeFactors.mpr ⟨hp,dp,nz⟩,le_rfl⟩
    · exact ⟨Nat.mem_primeFactors.mpr ⟨hq,dq,nz⟩,lt.le⟩
  obtain ⟨i,hi,_,top,r,hr,gone⟩ := first_in (K := 2) (Y := p) h nt (fun j _ _ => rise j)
    high {p,q} (by simp [lt.ne]) (by decide) (by omega) mem
  have wipe := removed_wipe h hi (mem_load gone).1
  have rinfo := mem r hr
  have floor' := hf i (by omega) r (by omega) (Nat.prime_of_mem_primeFactors rinfo.1)
    wipe.2.1 wipe.2.2
  have price : p^2 ≤ g i := (Nat.pow_le_pow_left rinfo.2 2).trans
    (Nat.le_of_dvd (h.gpos i) wipe.1)
  rw [prod_insert (by simp [lt.ne] : p ∉ ({q} : Finset ℕ)),prod_singleton] at top
  refine price_gap (h.apos i) ?_ ((Nat.mul_le_mul_right _ price).trans_lt
    (h.step i).gap) floor'
  nlinarith only [cut,top,Nat.mul_le_mul_left p lt.le]

def InBand (d : ℕ → ℕ) (p l m q : ℕ) :=
  q = p ∨ ∃ j, l ≤ j ∧ j < m ∧ q.Prime ∧ q ∣ d j

/-- The same gap constant works throughout the interval, across
different choices and within a single choice. -/
def Spaced (a d : ℕ → ℕ) (p l m K : ℕ) :=
  (∀ q r, InBand d p l m q → InBand d p l m r → q < r → q^2 < K*r) ∧
  (∀ j, l ≤ j → j < m → ∀ q, q.Prime → q ∣ d j → p < q ∧ a j < K*q)

theorem band_gap (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (hu : ¬ ∃ M, ∀ j, a j ≤ M) (hf : FloorAt a b N C)
    (blk : Band a b d g p l m) (pp : p.Prime) (nl : N ≤ l)
    (big : 400*gapK C + 20*N + 300 ≤ p) : Spaced a d p l m (gapK C) := by
  have level (j) (hj : l ≤ j) (jm : j ≤ m) : a j ≤ p^2 := by
    have := (blk.level _ hj jm).2
    have : 300*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have mem (q : ℕ) (hq : InBand d p l m q) : q.Prime ∧ q ∣ b m ∧ p < 20*q := by
    rcases hq with rfl|⟨j,hj,jm,hq,dq⟩
    · exact ⟨pp,blk.prime m blk.time.le le_rfl,by omega⟩
    exact ⟨hq,enters h blk.one hj jm le_rfl dq,blk.rough j hj jm q hq dq⟩
  have gaps (q r) (hq : InBand d p l m q) (hr : InBand d p l m r) (lt : q < r) :
      q^2 < gapK C*r := by
    obtain ⟨pq,dq,bq⟩ := mem _ hq
    obtain ⟨pr,dr,_⟩ := mem _ hr
    exact square_gap h rise hu hf (nl.trans blk.time.le) pq pr lt (by omega) dq dr
      ((level _ blk.time.le le_rfl).trans (by nlinarith only [Nat.pow_le_pow_left bq.le 2]))
  refine ⟨gaps,?_⟩
  intro j hj jm q pq dq
  have hq : InBand d p l m q := Or.inr ⟨j,hj,jm,pq,dq⟩
  have hit : InBand d p l m p := Or.inl rfl
  have lt : p < q := by
    rcases lt_trichotomy p q with hlt|eq|hlt
    · exact hlt
    · exact False.elim (Burn.fresh h (blk.one j hj jm) pq dq
        (eq ▸ blk.prime j hj jm.le))
    have e := gaps _ _ hq hit hlt
    have bq := (mem _ hq).2.2
    have e' : q < 20*gapK C := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le q)
      nlinarith only [e,Nat.mul_le_mul_left (gapK C) bq.le]
    omega
  exact ⟨lt,(level j hj jm.le).trans_lt (gaps _ _ hit hq lt)⟩

end OddGreedy.PowerTest.Signal
