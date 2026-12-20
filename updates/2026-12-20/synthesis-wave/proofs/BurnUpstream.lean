import BurnBand
import BurnTerminate
import Support

/-!
# Long intervals with both 3 and a large prime in the denominator

Use the fixed-start rank estimate before selecting a persistent prime.
The resulting blocks are on one and the same actual trajectory.
-/

open Finset Filter Erdos282 OddAudit OddSynthesis
namespace OddGreedy.Burn
variable {x : ℚ} {s n t H : ℕ} {a b d g : ℕ → ℕ}

theorem growth_of_unbounded (hu : ¬ ∃ M, ∀ i, a i ≤ M) (N H : ℕ) :
    ∃ j ≥ N, H ≤ a j := by
  push Not at hu
  obtain ⟨j,hj⟩ := hu (H + ∑ i ∈ range N, a i)
  refine ⟨j,?_,by omega⟩
  by_contra! lt
  have := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.mpr lt)
  omega

theorem survives (hu : ¬ ∃ M, ∀ i, A x s i ≤ M) :
    ¬ (greedyUnitFractionRem {i | Odd i} x =ᶠ[atTop] 0) := by
  intro hz
  obtain ⟨k,hk⟩ := eventually_atTop.mp hz
  obtain ⟨j,hj,hp⟩ := growth_of_unbounded hu k 1
  have he : greedyUnitFractionRem {i | Odd i} x (s+j) = 0 := hk _ (by omega)
  simp [A,Forced.U,Forced.num,he] at hp

theorem rank (hx : x ∈ Set.Ioo 0 1)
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

theorem four_mul (ht : 4 ≤ t) : 4*t ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ (2 : ℕ)]; omega

/-- Every unbounded trajectory with this rise cap contains these
blocks arbitrarily far out, with arbitrarily large scale prime. -/
theorem upstream_bands (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ j, A x s (j+1) ≤ A x s j+3)
    (hu : ¬ ∃ M, ∀ i, A x s i ≤ M) :
    ∃ g, Trace (A x s) (B x s) (OddProjective.label x s) g ∧
      ∀ H, ∃ p l m, H ≤ l ∧ H ≤ p ∧ p.Prime ∧
        Band (A x s) (B x s) (OddProjective.label x s) g p l m := by
  have bad := survives hu
  obtain ⟨g,h,_⟩ := upstream_rounded hx ho hs bad
  refine ⟨g,h,?_⟩
  intro H
  let L := H+s+300+x.num.toNat+A x s 0
  have hl : 300 ≤ L := by unfold L; omega
  have rk := rank (s := s) (n := 3*L) (t := L) hx bad
    (by have := four_mul (show 4 ≤ L by omega); unfold L at *; omega)
  have big : ∃ p ∈ (B x s (3*L)).primeFactors, L ≤ p := by
    by_contra! small
    have sub : (B x s (3*L)).primeFactors ⊆ range L :=
      fun p hp => mem_range.mpr (small p hp)
    have := card_le_card sub
    rw [card_range] at this
    omega
  obtain ⟨p,hp,lp⟩ := big
  obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
  have low : 3*A x s (3*L) ≤ 2*p^2 := by
    have bound := walk (n := 0) (fun j _ => rise j) le_rfl (Nat.zero_le (3*L))
    have aux : A x s 0 ≤ L := by unfold L; omega
    have price : 300*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p (hl.trans lp)
    omega
  obtain ⟨l,m,late,bnd⟩ := band h rise pp (hl.trans lp) pd low
    (growth_of_unbounded hu (3*L) _)
  have := show H ≤ L by unfold L; omega
  exact ⟨p,l,m,by omega,by omega,pp,bnd⟩

/-- A high downward step with no cancellation, denominator divisible
by 3, and every prime in the choice above the indicated threshold. -/
def Fall (a b d : ℕ → ℕ) (j : ℕ) : Prop :=
  3 ∣ b j ∧ b (j+1) = b j * d j ∧ a (j+1)+3 ≤ a j ∧
    ∀ q, q.Prime → q ∣ d j → a j < 400*q^2

theorem Band.fall {p l m : ℕ} (h : Trace a b d g)
    (blk : Band a b d g p l m) (large : 300 ≤ p) :
    ∃ j, l ≤ j ∧ j < m ∧ p ≤ a j ∧ Fall a b d j := by
  obtain ⟨S,size,good,_⟩ := blk.falls
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨li,im,_,_,_,_,_,_,_,drop⟩ := good i hi
  obtain ⟨j,lj,jm,f⟩ : ∃ j, l ≤ j ∧ j < m ∧ a (j+1)+3 ≤ a j := by
    rcases drop with left|right
    · exact ⟨i,li,by omega,left⟩
    exact ⟨i+1,by omega,im,right⟩
  have price : 300*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p large
  obtain ⟨lo,up⟩ := blk.level j lj jm.le
  refine ⟨j,lj,jm,by omega,blk.three _ lj jm.le,multiply h (blk.one _ lj jm),f,?_⟩
  intro q pp qd
  have big := blk.rough j lj jm q pp qd
  nlinarith only [price,large,up,big]

/-- A boundedness test only on falls of at least three in the
presence of 3. At all cancellations there is no restriction. -/
theorem bounded_of_no_fall (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ j, A x s (j+1) ≤ A x s j+3)
    (none : ∀ j ≥ H, H ≤ A x s j → ¬ Fall (A x s) (B x s) (OddProjective.label x s) j) :
    ∃ M, ∀ i, A x s i ≤ M := by
  by_contra hu
  obtain ⟨g,h,blocks⟩ := upstream_bands hx ho hs rise hu
  obtain ⟨p,l,m,hl,hp,_,blk⟩ := blocks (H+300)
  obtain ⟨j,lj,_,aj,f⟩ := blk.fall h (by omega)
  exact none j (by omega) (by omega) f

theorem bounded_of_three_absent (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ j, A x s (j+1) ≤ A x s j+3)
    (absent : ∀ j ≥ H, H ≤ A x s j → ¬ 3 ∣ B x s j) :
    ∃ M, ∀ i, A x s i ≤ M :=
  bounded_of_no_fall hx ho hs rise (H := H) (fun j hj ha hf => absent j hj ha hf.1)

end OddGreedy.Burn
