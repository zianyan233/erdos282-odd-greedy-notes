import Pressure
import Support

/-!
# Many one-step returns from large heights

For every exponent strictly above one third the count is unconditional
under the rise cap and a subsequent crossing. The theorem for 51/200
uses the higher support rate. All rates are expressed by integer powers.
-/

open Finset Filter Erdos282 OddAudit
namespace OddGreedy.Pressure

variable {x : ℚ} {s n t v r C L T : ℕ}

private theorem rank (hx : x ∈ Set.Ioo 0 1)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (large : s+n+49+x.num.toNat ≤ 2^t) :
    s+n+1 ≤ (B x s n).primeFactors.card + t + 11 := by
  have hr : 0 < OMA.Shadows.R {j | Odd j} x (s+n+1) := by
    by_contra! he
    exact bad (eventually_atTop.mpr ⟨s+n+1, OMA.Support.freeze he⟩)
  have hk : 2^(s+n+1+48)*x.num.toNat ≤ 2^2^t := by
    refine (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := x.num.toNat)).le).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (OMA.Support.rank hx hr hk).1

private theorem pow_square (ht : 4 ≤ t) : t^2 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ (2 : ℕ)]; nlinarith

private theorem growth {a : ℕ → ℕ} (rise : ∀ j, a (j+1) ≤ a j + 3) (n : ℕ) :
    a n ≤ a 0 + 3*n := by
  induction n with
  | zero => simp
  | succ n ih => have := rise n; omega

private theorem rate_lemma (hv : 0 < v) (hr : v < 2*r) :
    2^(2*v+1)*v^(2*v) ≤ (v+2*r)^(2*v) := by
  have ha (k : ℕ) : (2*v)^k * (2*v+k) ≤ (v+2*r)^k * (2*v) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ : 2*v*(2*v+(k+1)) ≤ (2*v+k)*(v+2*r) := by
        nlinarith only [Nat.mul_le_mul_left (2*v+k) (show 2*v+1 ≤ v+2*r by omega),
          Nat.zero_le k]
      rw [pow_succ,pow_succ]
      calc
        _ = (2*v)^k * (2*v*(2*v+(k+1))) := by ring
        _ ≤ (2*v)^k * ((2*v+k)*(v+2*r)) := Nat.mul_le_mul_left _ h₁
        _ = (2*v)^k * (2*v+k) * (v+2*r) := by ring
        _ ≤ (v+2*r)^k * (2*v) * (v+2*r) := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  apply le_of_mul_le_mul_right _ (by omega : 0 < 2*v)
  refine le_trans (le_of_eq ?_) (ha (2*v))
  rw [mul_pow, pow_succ]
  ring

/-- No hypothesis on the prime factors of any choice or remainder.
For n = 4(2v+1)L, the indicated crossing forces at least L different
one-step returns with inputs above L squared. -/
theorem from_rank (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (rise : ∀ j, A x s (j+1) ≤ A x s j + 3)
    (hr : r ≤ v) (hr' : v < 2*r) (hC : 0 < C)
    (h₁ : s+49+x.num.toNat ≤ L) (h₂ : A x s 0 ≤ L) (h₃ : 12*(2*v+1)+1 ≤ L)
    (h₄ : (B x s 0 + 1)*(C * 2^(v+r) * 4^v) ≤ L)
    (hn : n = (2*v+1)*(4*L)) (time : n ≤ T) (high : A x s n + 3*B x s n ≤ A x s T) :
    L ≤ (drops (A x s) n T L C v r).card := by
  have hlarge := Nat.mul_le_mul_right L h₃
  have ha : A x s n ≤ L^2 := by
    nlinarith only [hlarge,h₂,growth rise n,hn]
  have hh : s+n+49+x.num.toNat ≤ 2^L := by
    apply le_trans _ (pow_square (by omega : 4 ≤ L))
    nlinarith only [hlarge,h₁,hn, Nat.zero_le (v*L),Nat.zero_le L]
  have hk := rank hx bad hh
  have hv : 0 < v := by omega
  have hm : 0 < C * 2^(v+r) * 4^v := by positivity
  have hp := upstream_pressure hx ho hs bad (fun j _ _ => rise j) time high
    (by omega) ha h₄ hr hv hC hm (Nat.le_self_pow (by omega : 2*r ≠ 0) _)
    (rate_lemma hv hr') hn.le
  rw [add_mul,one_mul] at hn
  omega

/-- Every sufficiently late fast cut forces linearly many deep drops
at the indicated crossing, for any prescribed constant C. -/
theorem from_fast (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (rise : ∀ j, A x s (j+1) ≤ A x s j + 3)
    (hC : 0 < C) (large : 4000 ≤ n/1000) (ha : A x s 0 ≤ n/1000)
    (hb : (B x s 0 + 1)*(32*C) ≤ n/1000)
    (fast : 4*n ≤ 3*(B x s n).primeFactors.card)
    (time : n ≤ T) (high : A x s n + 3*B x s n ≤ A x s T) :
    n ≤ 350*(drops (A x s) n T (n/1000) C 149 51).card := by
  have height' : A x s n ≤ (n/1000)^2 := by
    have := growth rise n
    have h := Nat.mul_le_mul_left (n/1000) large
    rw [sq]
    omega
  have scale : C * 2^(149+51) * 4^149 ≤ (32*C)^(2*51) := by
    rw [mul_pow, mul_assoc, mul_comm C]
    exact Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) C)
  have hp := upstream_pressure (n := n) (m := 109) (l := 82) (k := n/82+1)
    (v := 149) (r := 51) (C := C) hx ho hs bad (fun j _ _ => rise j) time high
    (by omega) height' hb (by decide) (by decide) hC (by positivity) scale (by decide) (by omega)
  omega

/-- An unbounded tail with rises at most three must have one-step returns
below every power strictly above one third, by every fixed factor. -/
theorem returns (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (rise : ∀ j, A x s (j+1) ≤ A x s j + 3)
    (grow : ∀ N H, ∃ j ≥ N, H ≤ A x s j)
    (hr : r ≤ v) (hr' : v < 2*r) (hC : 0 < C) (N : ℕ) :
    ∃ j ≥ N, N < A x s j ∧ C*A x s (j+1)^(v+r) < A x s j^r := by
  let L := N + (s+49+x.num.toNat) + A x s 0 + (12*(2*v+1)+1) +
    (B x s 0 + 1)*(C * 2^(v+r) * 4^v)
  let n := (2*v+1)*(4*L)
  obtain ⟨T,ht,hh⟩ := grow n (A x s n + 3*B x s n)
  have hp := from_rank (L := L) hx ho hs bad rise hr hr' hC (by unfold L; omega)
    (by unfold L; omega) (by unfold L; omega) (by unfold L; omega) rfl ht hh
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by unfold L; omega : 0 < L) hp)
  obtain ⟨hi,hl,hret⟩ := mem_filter.mp hj
  have hnj := (mem_Ico.mp hi).1
  have hnn : N ≤ L := by unfold L; omega
  have hl' := Nat.le_mul_of_pos_left (4*L) (by omega : 0 < 2*v+1)
  exact ⟨j,by omega,
    (hnn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) L)).trans_lt hl,hret⟩

/-- At cofinally many cuts with four primes per three steps, the
one-step exponent can be taken strictly below one third. -/
theorem fast_returns (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (rise : ∀ j, A x s (j+1) ≤ A x s j + 3)
    (grow : ∀ N H, ∃ j ≥ N, H ≤ A x s j)
    (fast : ∀ N, ∃ n ≥ N, 4*n ≤ 3*(B x s n).primeFactors.card)
    (hC : 0 < C) (N : ℕ) :
    ∃ j ≥ N, N < A x s j ∧ C*A x s (j+1)^200 < A x s j^51 := by
  obtain ⟨n,hn,hf⟩ := fast (1000*(N+4000+A x s 0+(B x s 0+1)*(32*C)))
  obtain ⟨T,ht,hh⟩ := grow n (A x s n + 3*B x s n)
  have hp := from_fast hx ho hs bad rise hC (by omega) (by omega) (by omega) hf ht hh
  have hpos : 0 < (drops (A x s) n T (n/1000) C 149 51).card := by omega
  obtain ⟨j,hj⟩ := card_pos.mp hpos
  obtain ⟨hi,hl,hret⟩ := mem_filter.mp hj
  have hnj := (mem_Ico.mp hi).1
  have hnn : N ≤ n/1000 := by omega
  exact ⟨j,by omega,(hnn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans_lt hl,hret⟩

#print axioms from_rank
#print axioms from_fast
#print axioms returns
#print axioms fast_returns
end OddGreedy.Pressure
