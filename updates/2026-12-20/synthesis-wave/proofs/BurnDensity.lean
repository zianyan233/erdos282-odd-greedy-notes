import BurnPower

/-!
# Linear counts of power drops for any fixed additive cap

Erase the old primes first lost on qualifying drops. Too many remaining
primes would give a geometric cluster, forcing another qualifying drop
among those remaining primes.
-/

open Finset OddAudit OddSynthesis OddGreedy.Pressure Filter Erdos282
namespace OddGreedy.Burn
variable {a b d g : ℕ → ℕ} {Y n T K v w r C L : ℕ}

/-- Each counted index is a power drop and the first loss of at least
one prime at least Y from the cut. -/
noncomputable def returns (a b : ℕ → ℕ) (n T Y C w r : ℕ) :=
  (drops a n T Y C w r) ∩ losses b Y n T

theorem density (h : Trace a b d g) (time : n ≤ T)
    (rise : ∀ j, n ≤ j → j < T → a (j+1) ≤ a j+(K+1))
    (high : a n+(K+1)*b n ≤ a T)
    (hk : 2 ≤ K) (base : K+3 ≤ Y) (cut : a n ≤ Y^2)
    (height' : b 0+1 ≤ Y) (hv : 0 < v) (hn : n = (2*v+1)*L)
    (rate' : score v K*w < 2*(w+r)*v^K)
    (large : (C*2^(w+r)*(K+2)^w)^(v^K) < Y) :
    (b n).primeFactors.card <
      Y + (2*v*L+K) + K*(returns a b n T Y C w r).card := by
  classical
  let D := returns a b n T Y C w r
  let V := D.biUnion (load b Y n)
  let S := ((b n).primeFactors.filter (Y ≤ ·)) \ V
  have paid : V.card ≤ D.card*K := by
    have cap (i) (hi : i ∈ D) : (load b Y n i).card ≤ K := by
      obtain ⟨hn,ht,_⟩ := mem_loss h (mem_inter.mp hi).2
      apply Nat.le_of_lt_succ
      apply capacity h hn (fun j hj hj' => rise j hj (hj'.trans ht))
      have hh := Nat.pow_le_pow_right (by omega : 0 < Y) (show 2 ≤ K+1 by omega)
      have h₂ : 2 ≤ Y^(K+1) := (show 2 ≤ Y by omega).trans (Nat.le_self_pow (by omega) _)
      rw [sq (Y^(K+1))]
      exact Nat.mul_le_mul h₂ (cut.trans hh)
    calc
      V.card ≤ ∑ i ∈ D, (load b Y n i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ D, K := sum_le_sum cap
      _ = D.card*K := by simp
  have old (q) (hq : q ∈ S) : q ∈ (b n).primeFactors ∧ Y ≤ q :=
    mem_filter.mp (mem_sdiff.mp hq).1
  have free : S.card < 2*v*L+K := by
    by_contra! many
    have hb := (h.apos 0).trans (h.proper 0)
    have upper (q) (hq : q ∈ S) : q < (b 0+1)^(2^((2*v+1)*L)) := by
      have le := Nat.le_of_dvd ((h.apos n).trans (h.proper n))
        (Nat.dvd_of_mem_primeFactors (old q hq).1)
      rw [← hn]
      have := height h n
      omega
    obtain ⟨p,hp,U,sub,sz,minp,low⟩ := cluster hv (by omega : 0 < K)
      (by omega : 1 < b 0+1) many (fun q hq => height'.trans (old q hq).2) upper
    obtain ⟨i,hi,q,hq,mem⟩ := force_drop h time rise high hk base cut rate' large
      U sz (old p hp).2 (fun q hq => ⟨(old _ (sub hq)).1,minp q hq⟩) low
    have hit : i ∈ D := mem_inter.mpr ⟨hi,mem_filter.mpr ⟨(mem_filter.mp hi).1,q,mem⟩⟩
    exact (mem_sdiff.mp (sub hq)).2 (mem_biUnion.mpr ⟨i,hit,mem⟩)
  have cover : (b n).primeFactors ⊆ range Y ∪ S ∪ V := by
    intro p hp
    by_cases pv : p ∈ V
    · exact mem_union.mpr (.inr pv)
    apply mem_union.mpr
    left
    rcases lt_or_ge p Y with lt|le
    · exact mem_union.mpr (.inl (mem_range.mpr lt))
    exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,le⟩,pv⟩))
  have hc := (card_le_card cover).trans (card_union_le _ _)
  have hs := card_union_le (range Y) S
  rw [card_range] at hs
  rw [mul_comm D.card] at paid
  change (b n).primeFactors.card < Y+(2*v*L+K)+K*D.card
  omega

theorem square_exp (h : 4 ≤ Y) : Y^2 ≤ 2^Y := by
  induction Y, h using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ (2 : ℕ)]; nlinarith

variable {x : ℚ} {s : ℕ}

set_option maxHeartbeats 1200000 in
theorem upstream_density (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (rise : ∀ j, A x s (j+1) ≤ A x s j+(K+1))
    (hk : 2 ≤ K) (expo : (2^K-1)*w < 2*(w+r)) (hv : 4^K*w < v)
    (base : K+s+49+x.num.toNat+A x s 0+B x s 0 ≤ Y)
    (scale : ((K+1)*((2*v+1)*(K+3))+1) ≤ Y)
    (large : (C*2^(w+r)*(K+2)^w)^(v^K) < Y)
    (hn : n = (2*v+1)*((K+3)*Y)) (time : n ≤ T)
    (high : A x s n+(K+1)*B x s n ≤ A x s T) :
    Y ≤ (returns (A x s) (B x s) n T Y C w r).card := by
  obtain ⟨_,h,_⟩ := upstream_rounded hx ho hs bad
  have sqr := Nat.mul_le_mul_right Y scale
  have cut : A x s n ≤ Y^2 := by
    have le := walk (n := 0) (fun j _ => rise j) le_rfl (Nat.zero_le n)
    rw [Nat.sub_zero,hn] at le
    rw [add_mul,one_mul,mul_assoc (K+1),mul_assoc (2*v+1)] at sqr
    rw [hn,sq]
    omega
  have scale' : (2*v+1)*(K+3)+1 ≤ Y := by
    have := Nat.le_mul_of_pos_left ((2*v+1)*(K+3)) (show 0 < K+1 by omega)
    omega
  have rk : s+n+49+x.num.toNat ≤ 2^Y := by
    apply le_trans _ (square_exp (by omega : 4 ≤ Y))
    have := Nat.mul_le_mul_right Y scale'
    rw [add_mul,one_mul,mul_assoc,← hn] at this
    rw [sq]
    omega
  have count := rank hx bad rk
  have bd := density h time (fun j _ _ => rise j) high hk (by omega) cut (by omega)
    (by omega : 0 < v) hn (score_rate expo hv) large
  rw [add_mul,one_mul] at hn
  have diff : (K+3)*Y = K*Y + 3*Y := by ring
  by_contra! lt
  have more := Nat.mul_le_mul_left K lt.le
  omega

end OddGreedy.Burn
