import BurnNine

/-!
# Uncancelled short falls and large cancellation returns

A gain of 12p+26 in any part of a band produces a fall of at least
nine in at most three steps there. All these steps are uncancelled,
and all their choice factors exceed the height-dependent threshold.
-/

open Finset Filter Erdos282 OddAudit OddSynthesis OddGreedy.Pressure
namespace OddGreedy.Burn
variable {a b d g : ℕ → ℕ} {p l m u v H s : ℕ} {x : ℚ}

def ShortFall (a b d : ℕ → ℕ) (j k : ℕ) : Prop :=
  j < k ∧ k ≤ j+3 ∧ a k+9 ≤ a j ∧
    ∀ i, j ≤ i → i < k → 3 ∣ b i ∧ b (i+1) = b i*d i ∧
      ∀ q, q.Prime → q ∣ d i → a i < 400*q^2

theorem Band.short (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (blk : Band a b d g p l m) (pp : p.Prime) (large : 300 ≤ p)
    (lu : l ≤ u) (uv : u ≤ v) (vm : v ≤ m)
    (gain' : a u + 12*p+26 ≤ a v) :
    ∃ j k, u ≤ j ∧ k ≤ v ∧ p ≤ a j ∧ ShortFall a b d j k := by
  have len := walk (n := u) (fun j _ => rise j) le_rfl uv
  have lo := walk (n := u) (fun j _ => rise j) le_rfl (show u ≤ u+2 by omega)
  have hi := walk (n := v-2) (fun j _ => rise j) le_rfl (show v-2 ≤ v by omega)
  have val (i) (li : l ≤ i) (im : i ≤ m) : p ≤ a i := by
    have := (blk.level i li im).1
    have : 300*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p large
    omega
  obtain ⟨t,ut,tv,ht⟩ := turn h rise pp (by omega) (show u+2 ≤ v-2 by omega)
    (fun j hj hj' => blk.prime j (by omega) (by omega))
    (fun j hj hj' => blk.one j (by omega) (by omega)) (by omega)
  let i := t-2
  have eq : i+2=t := by unfold i; omega
  obtain ⟨j,k,ij,jk,ki,short,drop⟩ := nine (i := i) h rise (by rwa [eq])
    (fun j hj => blk.three _ (by omega) (by omega))
    (fun j hj => blk.one _ (by omega) (by omega))
    (le_trans (by omega : 6 ≤ p) (val _ (by omega) (by omega)))
  refine ⟨j,k,by omega,by omega,val _ (by omega) (by omega),jk,short,drop,?_⟩
  intro w jw wk
  refine ⟨blk.three _ (by omega) (by omega),multiply h (blk.one _ (by omega) (by omega)),?_⟩
  intro q pq qd
  have big := blk.rough w (by omega) (by omega) q pq qd
  have top := (blk.level w (by omega) (by omega)).2
  have price : 300*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p large
  nlinarith only [big,top,price,large]

theorem Band.short_fall (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (blk : Band a b d g p l m) (pp : p.Prime) (large : 300 ≤ p) :
    ∃ j k, l ≤ j ∧ k ≤ m ∧ p ≤ a j ∧ ShortFall a b d j k := by
  apply blk.short h rise pp large le_rfl blk.time.le le_rfl
  have := blk.gain
  have : 300*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p large
  omega

theorem bounded_of_no_short_fall (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ j, A x s (j+1) ≤ A x s j+3)
    (none : ∀ j ≥ H, H ≤ A x s j → ∀ k,
      ¬ ShortFall (A x s) (B x s) (OddProjective.label x s) j k) :
    ∃ M, ∀ i, A x s i ≤ M := by
  by_contra hu
  obtain ⟨_,h,blocks⟩ := upstream_bands hx ho hs rise hu
  obtain ⟨p,l,m,hl,hp,pp,blk⟩ := blocks (H+300)
  obtain ⟨j,k,lj,_,pj,short⟩ := blk.short_fall h rise pp (by omega)
  exact none j (by omega) (by omega) k short

/-- If all the specified individual uncancelled falls have size at
most three, unboundedness forces three consecutive falls of three.
Equivalently, the disjunction below is necessary arbitrarily late. -/
theorem sharp_alternative (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ j, A x s (j+1) ≤ A x s j+3)
    (hu : ¬ ∃ M, ∀ i, A x s i ≤ M) (H : ℕ) :
    ∃ j ≥ H, H ≤ A x s j ∧
      ((A x s (j+1)+5 ≤ A x s j ∧ Fall (A x s) (B x s) (OddProjective.label x s) j) ∨
       ∀ i, j ≤ i → i < j+3 →
         A x s (i+1)+3 = A x s i ∧ Fall (A x s) (B x s) (OddProjective.label x s) i) := by
  obtain ⟨_,h,blocks⟩ := upstream_bands hx ho hs rise hu
  obtain ⟨p,l,m,hl,hp,pp,blk⟩ := blocks (H+300)
  obtain ⟨j,k,lj,km,pj,jk,kj,drop,clean⟩ := blk.short_fall h rise pp (by omega)
  have mark (i) (ji : j ≤ i) (ik : i < k) (ge : A x s (i+1)+3 ≤ A x s i) :
      Fall (A x s) (B x s) (OddProjective.label x s) i := by
    obtain ⟨dv,eq,rough⟩ := clean i ji ik
    exact ⟨dv,eq,ge,rough⟩
  by_cases big : ∃ i, j ≤ i ∧ i < k ∧ A x s (i+1)+5 ≤ A x s i
  · obtain ⟨i,ji,ik,fall⟩ := big
    have := (blk.level i (by omega) (by omega)).1
    have : 300*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p (by omega)
    exact ⟨i,by omega,by omega,Or.inl ⟨fall,mark i ji ik (by omega)⟩⟩
  push Not at big
  have cap (i) (ji : j ≤ i) (ik : i < k) : A x s i ≤ A x s (i+1)+3 := by
    have := big i ji ik
    have := Four.parity h i
    omega
  have c₁ := cap j le_rfl jk
  have lt : j+1 < k := lt_of_le_of_ne jk (by intro eq; rw [← eq] at drop; omega)
  have c₂ := cap (j+1) (by omega) lt
  change A x s (j+1) ≤ A x s (j+2)+3 at c₂
  have eq : k = j+3 := by
    by_contra! ne
    rw [show k = j+2 by omega] at drop
    omega
  have c₃ : A x s (j+2) ≤ A x s (j+3)+3 := cap (j+2) (by omega) (by omega)
  rw [eq] at drop
  refine ⟨j,by omega,by omega,Or.inr ?_⟩
  intro i ji ik
  have fall : A x s (i+1)+3 = A x s i := by
    rcases (show i=j ∨ i=j+1 ∨ i=j+2 by omega) with e|e|e <;>
      rw [e] <;> (try simp only [Nat.add_assoc,Nat.reduceAdd]) <;> omega
  exact ⟨fall,mark _ ji (by omega) fall.le⟩

end OddGreedy.Burn
