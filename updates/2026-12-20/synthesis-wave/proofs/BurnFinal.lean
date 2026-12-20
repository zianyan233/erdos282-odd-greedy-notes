import BurnAP
import BurnDensity
import Unified

/-!
# Power returns and uncancelled stretches on the same trajectory

For any fixed additive cap J = K+1 the exponent threshold for this
argument is 1 - 2/(2^K-1). Every marked fall erases an old prime and
is measured against its own input. For J = 3 the very same prime also
forces the preceding interval with rough choices and downward turns.
-/

open Finset Filter Erdos282 OddAudit OddSynthesis OddGreedy.Pressure
namespace OddGreedy.Burn
variable {a b d g : ℕ → ℕ} {x : ℚ} {s H K r w C Y n T i : ℕ}

theorem witness (h : Trace a b d g) (hi : i ∈ returns a b n T Y C w r) :
    n ≤ i ∧ i < T ∧ Y^2 < a i ∧ C*a (i+1)^(w+r) < a i^r ∧
      ∃ p, p.Prime ∧ Y ≤ p ∧ (∀ j, n ≤ j → j ≤ i → p ∣ b j) ∧
        Wipe b g i p ∧ p^2 < a i := by
  obtain ⟨drop,loss⟩ := mem_inter.mp hi
  obtain ⟨hn,ht,p,mem,le,keep,wipe,_,tiny⟩ := mem_loss h loss
  obtain ⟨_,big,cut⟩ := mem_filter.mp drop
  exact ⟨hn,ht,big,cut,p,Nat.prime_of_mem_primeFactors mem,le,keep,wipe,
    (Nat.le_of_dvd (h.gpos i) wipe.1).trans_lt tiny⟩

theorem many_returns (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ j, A x s (j+1) ≤ A x s j+(K+1))
    (hk : 2 ≤ K) (expo : (2^K-1)*w < 2*(w+r)) (hu : ¬ ∃ M, ∀ j, A x s j ≤ M)
    (C H : ℕ) :
    ∃ Y n T, H ≤ Y ∧ Y ≤ n ∧ 3*A x s n ≤ 2*Y^2 ∧
      Y ≤ (returns (A x s) (B x s) n T Y C w r).card := by
  let v := 4^K*w+1
  let D := (K+1)*((2*v+1)*(K+3))
  let Y := H+K+s+49+x.num.toNat+A x s 0+B x s 0+3*(D+1)+(C*2^(w+r)*(K+2)^w)^(v^K)
  let n := (2*v+1)*((K+3)*Y)
  obtain ⟨T,time,high⟩ := growth_of_unbounded hu n (A x s n+(K+1)*B x s n)
  have size : 3*(D+1) ≤ Y := by unfold Y; omega
  have yn : Y ≤ n := (Nat.le_mul_of_pos_left Y (by omega : 0 < K+3)).trans
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*v+1))
  have small : 3*A x s n ≤ 2*Y^2 := by
    have le := walk (n := 0) (fun j _ => rise j) le_rfl (Nat.zero_le n)
    rw [Nat.sub_zero] at le
    have eq : (K+1)*n = D*Y := by unfold n D; ring
    have h0 : A x s 0 ≤ Y := by unfold Y; omega
    have := Nat.mul_le_mul_right Y size
    rw [mul_assoc,add_mul,one_mul] at this
    rw [sq]
    omega
  refine ⟨Y,n,T,by unfold Y; omega,yn,small,?_⟩
  apply upstream_density hx ho hs (survives hu) rise hk expo (v := v) _ _ _ _ rfl time high
  · unfold v; omega
  · unfold Y; omega
  · change D+1 ≤ Y; omega
  · unfold Y; omega

/-- The lower floor is tested only at actual disappearances of
large primes. No cancellation bound is assumed. -/
theorem bounded_of_loss_floor (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ j, A x s (j+1) ≤ A x s j+(K+1))
    (hk : 2 ≤ K) (expo : (2^K-1)*w < 2*(w+r))
    (floor : ∀ j ≥ H, ∀ p ≥ H, p.Prime → p ∣ B x s j → ¬ p ∣ B x s (j+1) →
      A x s j^r ≤ C*A x s (j+1)^(w+r)) :
    ∃ M, ∀ j, A x s j ≤ M := by
  by_contra hu
  obtain ⟨Y,n,T,hy,yn,_,many⟩ := many_returns hx ho hs rise hk expo hu C (H+1)
  obtain ⟨_,h,_⟩ := upstream_rounded hx ho hs (survives hu)
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < Y) many)
  obtain ⟨nj,_,_,cut,p,pp,le,_,wipe,_⟩ := witness h hj
  exact cut.not_ge (floor j (by omega) p (by omega) pp wipe.2.1 wipe.2.2)

/-- At rise cap five, for example, the exponent 7/8 is admissible. -/
theorem bounded_five (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ j, A x s (j+1) ≤ A x s j+5)
    (floor : ∀ j ≥ H, ∀ p ≥ H, p.Prime → p ∣ B x s j → ¬ p ∣ B x s (j+1) →
      A x s j^7 ≤ C*A x s (j+1)^8) :
    ∃ M, ∀ j, A x s j ≤ M :=
  bounded_of_loss_floor (K := 4) (r := 7) (w := 1) hx ho hs rise (by decide) (by decide) floor

/-- A clocked version of the three-rise result. Every listed step
has its own old prime and an earlier block forced by that prime. -/
theorem paired_returns (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ j, A x s (j+1) ≤ A x s j+3)
    (expo : w < 2*r) (hu : ¬ ∃ M, ∀ j, A x s j ≤ M) (C H : ℕ) :
    ∃ g Y n T, Trace (A x s) (B x s) (OddProjective.label x s) g ∧ H ≤ Y ∧ Y ≤ n ∧
      Y ≤ (returns (A x s) (B x s) n T Y C w r).card ∧
      ∀ i ∈ returns (A x s) (B x s) n T Y C w r,
        C*A x s (i+1)^(w+r) < A x s i^r ∧
        ∃ p l m, Y ≤ p ∧ p.Prime ∧ n ≤ l ∧ m ≤ i ∧
          Band (A x s) (B x s) (OddProjective.label x s) g p l m ∧
          (∀ j, n ≤ j → j ≤ i → p ∣ B x s j) ∧ Wipe (B x s) g i p := by
  obtain ⟨g,h,_⟩ := upstream_rounded hx ho hs (survives hu)
  obtain ⟨Y,n,T,hy,yn,small,many⟩ := many_returns (K := 2) (w := w) (r := r)
    hx ho hs rise (by decide) (by omega) hu C (H+300)
  refine ⟨g,Y,n,T,h,by omega,yn,many,?_⟩
  intro i hi
  obtain ⟨ni,_,_,cut,p,pp,le,keep,wipe,big⟩ := witness h hi
  have base := Nat.pow_le_pow_left le 2
  obtain ⟨l,m,nl,before,blk⟩ := band_until h rise pp (by omega) (keep n le_rfl ni)
    (by omega) ⟨i,ni,big.le⟩
  exact ⟨cut,p,l,m,le,pp,nl,before i ni big.le,blk,keep,wipe⟩

end OddGreedy.Burn
