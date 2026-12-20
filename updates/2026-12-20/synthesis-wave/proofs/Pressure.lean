import PressureCore
import R2Budget
import UpstreamSource
import AuditR2

/-!
# Denominator support forces distinct deep drops before a finite crossing

This applies to the reduced numerators of the recursion with deletions.
The rise restriction is imposed only between the cut and the crossing.
It is unnecessary to assume that the numerator is unbounded.
-/

open Finset Filter Erdos282 OddAudit
namespace OddGreedy.Pressure

variable {a b d g : ℕ → ℕ} {p q i n t T m l k r v C M L : ℕ}

private theorem pref (h : Trace a b d g) (j : ℕ) : Source.Prefix a b d g j :=
  ⟨fun i _ => h.apos i,fun i _ => (h.apos i).trans (h.proper i),
   fun i _ => (h.step i).ab,fun i _ => by have := h.dlarge i; omega,
   fun i _ => h.gpos i,fun i _ => (h.step i).eq,
   fun i _ => (h.step i).eq',fun i _ => (h.step i).gap⟩

theorem height (h : Trace a b d g) (n : ℕ) :
    b n + 1 ≤ (b 0 + 1)^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := h.step n
    have hd : d n < b n + 2 := by
      by_contra! hn
      have hh := Nat.mul_le_mul_left (a n) hn
      have hb := Nat.le_mul_of_pos_left (b n) (h.apos n)
      rw [hs.eq,mul_add] at hh
      have := hs.gap
      omega
    have hb : b (n+1) ≤ b n * d n := hs.eq' ▸ Nat.le_mul_of_pos_left _ (h.gpos n)
    rw [pow_succ (2 : ℕ),pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    nlinarith only [hb, Nat.mul_le_mul_left (b n) hd.le]

/-- An actual disappearance, including the square paid at that step. -/
def Wipe (b g : ℕ → ℕ) (j p : ℕ) : Prop :=
  p^2 ∣ g j ∧ p ∣ b j ∧ ¬ p ∣ b (j+1)

/-- Cost of removing a divisor between the two specified cuts. -/
private theorem lost (h : Trace a b d g) (hp : p.Prime) (hb : p ∣ b n)
    (hnt : n ≤ t) (ht : ¬ p ∣ b t) :
    ∃ j, n ≤ j ∧ j < t ∧ Wipe b g j p := by
  induction t, hnt using Nat.le_induction with
  | base => contradiction
  | succ i hi ih =>
    by_cases hh : p ∣ b i
    · refine ⟨i,hi,by omega,?_,hh,ht⟩
      have hs := pref h (i+1)
      have hv' := (hp.dvd_iff_one_le_factorization (hs.bpos i (by omega)).ne').mp hh
      have hn := mt (hp.dvd_iff_one_le_factorization (hs.bpos _ le_rfl).ne').mpr ht
      have hc := Budget.loss_price hs (Nat.lt_succ_self i) hp hv' (by omega)
      exact (hp.pow_dvd_iff_le_factorization (h.gpos i).ne').mpr (by omega)
    obtain ⟨j,hj,hj',hv⟩ := ih hh
    exact ⟨j,hj,by omega,hv⟩

/-- On the whole interval up to the first crossing, one of the
two primes must have vanished before the input exceeds the barrier. -/
theorem barrier (h : Trace a b d g)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j + 3)
    (time : n ≤ T) (high : a n + 3*p*q ≤ a T)
    (hp : p ∈ (b n).primeFactors) (hq : q ∈ (b n).primeFactors)
    (hl : 3 < p) (hpq : p < q) :
    ∃ t, n ≤ t ∧ t ≤ T ∧ (¬p ∣ b t ∨ ¬q ∣ b t) ∧
      ∀ j, n ≤ j → j < t → a j < a n + 3*p*q := by
  obtain ⟨pp,_,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨pq,_,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨z,hz,hmax,hz₁,hz₂,hz₃⟩ := Budget.shifted (a n) pp pq hl hpq
  have he : ∃ i, n ≤ i ∧ z ≤ a i :=
    ⟨T,time,hmax.trans high⟩
  let t := Nat.find he
  have ht : t ≤ T := Nat.find_min' he ⟨time,hmax.trans high⟩
  have hs : n ≤ t ∧ z ≤ a t := Nat.find_spec he
  have hnt : n < t := lt_of_le_of_ne hs.1 (fun e => by have := congrArg a e; omega)
  have prior (j) (hj : n ≤ j) (hj' : j < t) : a j < z :=
    lt_of_not_ge (fun h' => Nat.find_min he hj' ⟨hj,h'⟩)
  have hm : ¬ p ∣ b t ∨ ¬ q ∣ b t := by
    by_contra! both
    have up := rise (t-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at up
    have below := prior (t-1) (by omega) (by omega)
    have h₁ : a t ≠ z := fun e => Nat.not_coprime_of_dvd_of_dvd pp.one_lt
      (e.symm ▸ hz₁) both.1 (h.step t).ab
    have h₂ : a t ≠ z+1 := fun e => Nat.not_coprime_of_dvd_of_dvd pq.one_lt
      (e.symm ▸ hz₂) both.2 (h.step t).ab
    have hc := (Nat.coprime_mul_iff_right.mp (h.step (t-1)).reduced).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hc
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3)
      (by omega : 3 ∣ a (t-1)) (by omega : 3 ∣ a t) hc
  exact ⟨t,hs.1,ht,hm,fun j hj hj' => (prior j hj hj').trans_le hmax⟩

/-- The shifted CRT obstruction, stopped at an actual finite crossing. -/
theorem crossing (h : Trace a b d g)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j + 3)
    (time : n ≤ T) (high : a n + 3*b n ≤ a T)
    (hp : p ∈ (b n).primeFactors) (hq : q ∈ (b n).primeFactors)
    (hl : 3 < p) (ha : a n ≤ p^2) (hpq : p < q) :
    ∃ j, n ≤ j ∧ j < T ∧ (Wipe b g j p ∨ Wipe b g j q) ∧ a j < 4*p*q := by
  obtain ⟨pp,hp',hb⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨pq,hq',_⟩ := Nat.mem_primeFactors.mp hq
  have hprod := Nat.le_of_dvd (Nat.pos_of_ne_zero hb)
    (((Nat.coprime_primes pp pq).mpr hpq.ne).mul_dvd_of_dvd_of_dvd hp' hq')
  obtain ⟨t,hn,ht,hm,prior⟩ := barrier h rise time
    (show a n + 3*p*q ≤ a T by rw [mul_assoc 3]; omega) hp hq hl hpq
  have upper (j) (hj : n ≤ j) (hj' : j < t) : a j < 4*p*q := by
    have hh := prior j hj hj'
    nlinarith only [hh,ha,Nat.mul_le_mul_left p hpq.le]
  rcases hm with hm|hm
  · obtain ⟨j,hj,hj',hv⟩ := lost h pp hp' hn hm
    exact ⟨j,hj,hj'.trans_le ht,.inl hv,upper j hj hj'⟩
  · obtain ⟨j,hj,hj',hv⟩ := lost h pq hq' hn hm
    exact ⟨j,hj,hj'.trans_le ht,.inr hv,upper j hj hj'⟩

/-- Distinct times of returns below the specified power, measured from
the preceding numerator itself. The inputs must also exceed L squared. -/
def drops (a : ℕ → ℕ) (n T L C v r : ℕ) : Finset ℕ :=
  (Ico n T).filter fun j => L^2 < a j ∧ C*a (j+1)^(v+r) < a j^r

/-- A prime is charged only when its square divides a cancellation
of size strictly below its fourth power. -/
def Charged (b g : ℕ → ℕ) (D : Finset ℕ) (p : ℕ) : Prop :=
  ∃ j ∈ D, Wipe b g j p ∧ g j < p^4

private theorem either_charged (h : Trace a b d g)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j + 3)
    (time : n ≤ T) (high : a n + 3*b n ≤ a T)
    (hp : p ∈ (b n).primeFactors) (hq : q ∈ (b n).primeFactors)
    (hl : 3 < p) (hL : L ≤ p) (ha : a n ≤ L^2) (hpq : p < q)
    (hr : r ≤ v) (hC : 0 < C) (scale : C * 2^(v+r) * 4^v ≤ M^(2*r))
    (bad : M^(2*r)*q^v < p^(v+2*r)) :
    Charged b g (drops a n T L C v r) p ∨ Charged b g (drops a n T L C v r) q := by
  obtain ⟨j,hj,hj',hd,top⟩ := crossing h rise time high hp hq hl
    (ha.trans (Nat.pow_le_pow_left hL 2)) hpq
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hg := h.gpos j
  have price : p^2 ≤ g j := by
    rcases hd with hd|hd
    · exact Nat.le_of_dvd hg hd.1
    · exact (Nat.pow_le_pow_left hpq.le 2).trans (Nat.le_of_dvd hg hd.1)
  have small : g j < a j := by
    have := Nat.mul_le_mul_left (g j) (h.two (j+1))
    have := (h.step j).gap
    omega
  have size := unique_size hp'.pos hr
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < C*2^(v+r))).trans scale) bad
  have mem : j ∈ drops a n T L C v r := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,hj'⟩,
      (Nat.pow_le_pow_left hL 2).trans_lt (price.trans_lt small),?_⟩
    exact lt_of_not_ge fun hf => bad.not_ge (separate (h.apos j) price top (h.step j).gap scale hf)
  have sz := small.trans (top.trans size)
  rcases hd with hd|hd
  · exact Or.inl ⟨j,mem,hd,sz⟩
  · exact Or.inr ⟨j,mem,hd,sz.trans_le (Nat.pow_le_pow_left hpq.le _)⟩

/-- Match all but m*k large primes of the cut to distinct later losses,
each occurring at a deep drop. -/
theorem matching (h : Trace a b d g)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j + 3)
    (time : n ≤ T) (high : a n + 3*b n ≤ a T)
    (hL : 3 < L) (ha : a n ≤ L^2) (base : (b 0 + 1)*M ≤ L)
    (hr : r ≤ v) (hv : 0 < v) (hC : 0 < C) (hM : 0 < M)
    (scale : C * 2^(v+r) * 4^v ≤ M^(2*r))
    (rate : 2^l * v^m ≤ (v+2*r)^m) (hn : n ≤ l*k) :
    ∃ (U : Finset ℕ) (f : ℕ → ℕ),
      ((b n).primeFactors.filter (L ≤ ·)).card ≤ m*k + U.card ∧
      Set.InjOn f U ∧ ∀ p ∈ U, p ∈ (b n).primeFactors ∧ L ≤ p ∧
        f p ∈ drops a n T L C v r ∧ Wipe b g (f p) p ∧ g (f p) < p^4 := by
  classical
  let S := (b n).primeFactors.filter (L ≤ ·)
  let D := drops a n T L C v r
  let U := S.filter (Charged b g D)
  have data (p : ℕ) (hp : p ∈ S \ U) :
      p ∈ (b n).primeFactors ∧ L ≤ p ∧ ¬ Charged b g D p := by
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    exact ⟨(mem_filter.mp hs).1,(mem_filter.mp hs).2,fun hh => hu (mem_filter.mpr ⟨hs,hh⟩)⟩
  have hb := (h.apos 0).trans (h.proper 0)
  have free : (S \ U).card ≤ m*k := by
    apply pack (n := n) (u := v+2*r) (r := 2*r) hM (by omega : 1 < b 0 + 1) hv
      (fun p hp => base.trans (data p hp).2.1) _ _ rfl rate hn
    · intro p hp
      have hh := Nat.le_of_dvd ((h.apos n).trans (h.proper n))
        (Nat.dvd_of_mem_primeFactors (data p hp).1)
      have := height h n
      omega
    · intro p hp q hq hpq
      obtain ⟨hp',hl,h₁⟩ := data p hp
      obtain ⟨hq',_,h₂⟩ := data q hq
      by_contra! bad
      exact (either_charged h rise time high hp' hq' (hL.trans_le hl) hl ha hpq
        hr hC scale bad).elim h₁ h₂
  have he := card_sdiff_add_card_eq_card (show U ⊆ S from filter_subset _ _)
  have info (p) (hp : p ∈ U) : p ∈ (b n).primeFactors ∧ L ≤ p :=
    mem_filter.mp (mem_filter.mp hp).1
  have hc : ∀ p ∈ U, Charged b g D p := fun p hp => (mem_filter.mp hp).2
  unfold Charged at hc
  choose! f hf hd hlt using hc
  refine ⟨U,f,show S.card ≤ m*k + U.card by omega,?_,fun p hp =>
    ⟨(info p hp).1,(info p hp).2,hf p hp,hd p hp,hlt p hp⟩⟩
  intro p hp q hq heq
  change p ∈ U at hp
  change q ∈ U at hq
  exact unique_charge (Nat.prime_of_mem_primeFactors (info p hp).1)
    (Nat.prime_of_mem_primeFactors (info q hq).1) (h.gpos (f p))
    (hd p hp).1 (heq.symm ▸ (hd q hq).1) (hlt p hp) (heq.symm ▸ hlt q hq)

/-- The number of primes at least L at one cut is at most m*k plus
the number of distinct deep drops before the crossing. -/
theorem pressure (h : Trace a b d g)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j + 3)
    (time : n ≤ T) (high : a n + 3*b n ≤ a T)
    (hL : 3 < L) (ha : a n ≤ L^2) (base : (b 0 + 1)*M ≤ L)
    (hr : r ≤ v) (hv : 0 < v) (hC : 0 < C) (hM : 0 < M)
    (scale : C * 2^(v+r) * 4^v ≤ M^(2*r))
    (rate : 2^l * v^m ≤ (v+2*r)^m) (hn : n ≤ l*k) :
    ((b n).primeFactors.filter (L ≤ ·)).card ≤ m*k + (drops a n T L C v r).card := by
  obtain ⟨U,f,hc,inj,hm⟩ := matching h rise time high hL ha base hr hv hC hM scale rate hn
  exact hc.trans (Nat.add_le_add_left
    (card_le_card_of_injOn f (fun p hp => (hm p hp).2.2.1) inj) _)

theorem all_primes (h : Trace a b d g)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j + 3)
    (time : n ≤ T) (high : a n + 3*b n ≤ a T)
    (hL : 3 < L) (ha : a n ≤ L^2) (base : (b 0 + 1)*M ≤ L)
    (hr : r ≤ v) (hv : 0 < v) (hC : 0 < C) (hM : 0 < M)
    (scale : C * 2^(v+r) * 4^v ≤ M^(2*r))
    (rate : 2^l * v^m ≤ (v+2*r)^m) (hn : n ≤ l*k) :
    (b n).primeFactors.card ≤ L + m*k + (drops a n T L C v r).card := by
  have hs : (b n).primeFactors ⊆ range L ∪ (b n).primeFactors.filter (L ≤ ·) := by
    intro p hp
    rcases lt_or_ge p L with hlt|hle
    · exact mem_union.mpr (.inl (mem_range.mpr hlt))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hp,hle⟩))
  have := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at this
  have := pressure h rise time high hL ha base hr hv hC hM scale rate hn
  omega

variable {x : ℚ} {s : ℕ}

/-- Version for the actual upstream function. It suffices to check the
rise hypothesis on the interval from n through T-1 on the shifted tail. -/
theorem upstream_pressure (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (survives : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (rise : ∀ j, n ≤ j → j < T → A x s (j+1) ≤ A x s j + 3)
    (time : n ≤ T) (high : A x s n + 3*B x s n ≤ A x s T)
    (hL : 3 < L) (ha : A x s n ≤ L^2) (base : (B x s 0 + 1)*M ≤ L)
    (hr : r ≤ v) (hv : 0 < v) (hC : 0 < C) (hM : 0 < M)
    (scale : C * 2^(v+r) * 4^v ≤ M^(2*r))
    (rate : 2^l * v^m ≤ (v+2*r)^m) (hn : n ≤ l*k) :
    (B x s n).primeFactors.card ≤ L + m*k + (drops (A x s) n T L C v r).card := by
  obtain ⟨d,g,h⟩ := upstream hx ho survives hs
  exact all_primes h rise time high hL ha base hr hv hC hM scale rate hn

/-- The slope 109/82 is strictly less than 4/3. Taking L of order
the square root of n costs only a sublinear error under the rise cap. -/
theorem four_thirds (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (survives : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (rise : ∀ j, n ≤ j → j < T → A x s (j+1) ≤ A x s j + 3)
    (time : n ≤ T) (high : A x s n + 3*B x s n ≤ A x s T)
    (ha : A x s n ≤ L^2) (base : (B x s 0 + 1)*32 ≤ L)
    (fast : 4*n ≤ 3*(B x s n).primeFactors.card) :
    n ≤ 246*(L + 109 + (drops (A x s) n T L 1 149 51).card) := by
  have hp := upstream_pressure (n := n) (m := 109) (l := 82) (k := n/82+1)
    (v := 149) (r := 51) (C := 1) hx ho hs survives rise time high
    (by omega) ha base (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  omega

#print axioms height
#print axioms crossing
#print axioms matching
#print axioms pressure
#print axioms all_primes
#print axioms upstream_pressure
#print axioms four_thirds
end OddGreedy.Pressure
