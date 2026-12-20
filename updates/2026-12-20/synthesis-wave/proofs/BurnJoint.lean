import BurnAlign

/-!
# Two prescribed progressions, a short fall, and a later first loss

All events refer to the same prime, the same cut and the same
trajectory. Different marked loss indices have different old primes.
-/

open Finset Filter Erdos282 OddAudit OddSynthesis OddGreedy.Pressure
open OddGreedy.Source.Pincer (smallParts erased tall_label actual labels)
namespace OddGreedy.Burn
variable {a b d g : ℕ → ℕ} {l m p D Y k L n T i j H w r C : ℕ} {x : ℚ}

theorem split_gain (rise : ∀ j, a (j+1) ≤ a j+3)
    (time : l ≤ m) (pos : 0 < D) (high : a l+D ≤ a m) :
    ∃ t, l ≤ t ∧ t ≤ m ∧ a l+D ≤ a t ∧ a t ≤ a l+D+2 := by
  have hit : ∃ j, l ≤ j ∧ a l+D ≤ a j := ⟨m,time,high⟩
  let t := Nat.find hit
  have ht : l ≤ t ∧ a l+D ≤ a t := Nat.find_spec hit
  have lt : l < t := lt_of_le_of_ne ht.1 (by intro e; rw [e] at ht; omega)
  have prev : a (t-1) < a l+D := lt_of_not_ge fun e =>
    Nat.find_min hit (show t-1 < t by omega) ⟨by omega,e⟩
  have := rise (t-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at this
  exact ⟨t,ht.1,Nat.find_min' hit ⟨time,high⟩,ht.2,by omega⟩

def Ordered (a b d : ℕ → ℕ) (l m L Y k : ℕ) : Prop :=
  ∃ u j z v, l ≤ u ∧ u+L ≤ j ∧ z ≤ v ∧ v+L ≤ m ∧
    a u%3=1 ∧ Progression a b d u L Y k ∧ ShortFall a b d j z ∧
    a v%3=2 ∧ Progression a b d v L Y k

theorem both_classes (Y k L : ℕ) :
    ∃ H ≥ 300, ∀ {a b d g : ℕ → ℕ} {p l m}, Trace a b d g →
      (∀ j, a (j+1) ≤ a j+3) → Band a b d g p l m → p.Prime → H ≤ p →
      Ordered a b d l m L Y k := by
  obtain ⟨D,hd,pick⟩ := aligned Y k L
  refine ⟨48*D+600,by omega,?_⟩
  intro a b d g p l m h rise blk pp hp
  have scale := Nat.mul_le_mul_right p hp
  have size := blk.gain
  have room : a l + 2*(D*(p+1)) + 12*p + 30 ≤ a m := by
    nlinarith only [size,scale,hp,hd]
  obtain ⟨s,ls,sm,as',as''⟩ := split_gain (D := D*(p+1)) rise blk.time.le (by positivity) (by omega)
  obtain ⟨t,st,tm,at',at''⟩ := split_gain (D := 12*p+26) rise sm (by omega) (by omega)
  obtain ⟨u,lu,us,one,P⟩ := pick h rise blk pp (by omega) le_rfl ls sm as' (Or.inl rfl)
  obtain ⟨j,z,sj,zt,_,fall⟩ := blk.short h rise pp (by omega) ls st tm (by omega)
  obtain ⟨v,tv,vm,two,Q⟩ := pick h rise blk pp (by omega) (ls.trans st) tm le_rfl
    (by omega) (Or.inr rfl)
  exact ⟨u,j,z,v,lu,us.trans sj,zt.trans tv,vm,one,P,fall,two,Q⟩

/-- Each of these events certifies the entire history for a single old
prime. The split choice and the power return occur on its first loss. -/
def History (a b d g : ℕ → ℕ) (n i p L Y k C w r : ℕ) : Prop :=
  p.Prime ∧ n ≤ i ∧ (∀ j, n ≤ j → j ≤ i → p ∣ b j) ∧ Wipe b g i p ∧
  p ∈ smallParts a d i ∧ C*a (i+1)^(w+r) < a i^r ∧
  ∃ l m, n ≤ l ∧ m ≤ i ∧ Band a b d g p l m ∧ Ordered a b d l m L Y k

theorem distinct {f : ℕ → ℕ} {S : Finset ℕ}
    (hist : ∀ i ∈ S, History a b d g n i (f i) L Y k C w r) :
    Set.InjOn f S := by
  have no (i) (hi : i ∈ S) (j) (hj : j ∈ S) (lt : i < j) : f i ≠ f j := by
    intro eq
    obtain ⟨_,ni,_,wipe,_⟩ := hist i hi
    have pd := (hist j hj).2.2.1 (i+1) (by omega) lt
    exact wipe.2.2 (eq.symm ▸ pd)
  intro i hi j hj eq
  exact le_antisymm (le_of_not_gt fun lt => no j hj i hi lt eq.symm)
    (le_of_not_gt fun lt => no i hi j hj lt eq)

set_option maxRecDepth 4000 in
/-- The fixed shift eight is used for the existing lower bound
on choice size. Y, k and L control the two progression tests. -/
theorem joint (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (rise : ∀ j, A x 8 (j+1) ≤ A x 8 j+3)
    (hu : ¬ ∃ M, ∀ j, A x 8 j ≤ M) (expo : w < 2*r) (C H Y k L : ℕ) :
    ∃ g Z n T, ∃ (S : Finset ℕ) (f : ℕ → ℕ), Trace (A x 8) (B x 8) (labels x) g ∧
      H ≤ Z ∧ Z ≤ n ∧ Z ≤ S.card ∧ S ⊆ Ico n T ∧ Set.InjOn f S ∧
      ∀ i ∈ S, Z ≤ f i ∧ History (A x 8) (B x 8) (labels x) g n i (f i) L Y k C w r := by
  classical
  obtain ⟨D,_,force⟩ := both_classes Y k L
  obtain ⟨g,Z,n,T,h,zh,zn,count,each⟩ := paired_returns hx ho (by decide : 6 ≤ 8)
    rise expo hu C (H+D+A x 8 0+5)
  obtain ⟨_,hd,_,_⟩ := actual hx ho (survives hu)
  let S := returns (A x 8) (B x 8) n T Z C w r
  have history (i) (hi : i ∈ S) :
      ∃ p, Z ≤ p ∧ History (A x 8) (B x 8) (labels x) g n i p L Y k C w r := by
    obtain ⟨drop,p,l,m,le,pp,nl,mi,blk,pers,wipe⟩ := each i hi
    have ni : n ≤ i := nl.trans (blk.time.le.trans mi)
    have pr := prefixTrace h (i+1)
    have tall := tall_label pr hd (Nat.lt_succ_self i) (by omega)
    have split := erased pr (Nat.lt_succ_self i) (h.two _) tall pp wipe.2.1 wipe.2.2
    exact ⟨p,le,pp,ni,pers,wipe,split,drop,l,m,nl,mi,blk,force h rise blk pp (by omega)⟩
  choose! f hf hist using history
  exact ⟨g,Z,n,T,S,f,h,by omega,zn,count,fun i hi => (mem_filter.mp (mem_inter.mp hi).1).1,
    distinct hist,fun i hi => ⟨hf i hi,hist i hi⟩⟩

end OddGreedy.Burn
