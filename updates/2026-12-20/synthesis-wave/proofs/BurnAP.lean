import BurnGeneral

/-!
# Long progressions of common difference three on the same trajectory

Inside the high interval, three is present throughout the denominator.
Consequently the interior of a strictly increasing interval consists
entirely of rises by three. The interval can be chosen with rich
numerators and with no small prime factors in any choice.
-/

open Filter Erdos282 OddAudit OddSynthesis
namespace OddGreedy.Burn
variable {x : ℚ} {s N Y k r : ℕ} {a b d g : ℕ → ℕ}

/-- All three requirements are simultaneous on the indicated interval.
The second prime restriction scales with the actual height. -/
def Progression (a b d : ℕ → ℕ) (u r Y k : ℕ) : Prop :=
  (∀ j, u ≤ j → j ≤ u+r → Rich (a j) Y k ∧ 3 ∣ b j ∧
    ∀ q ≤ Y, q.Prime → q ∣ b j → q = 3) ∧
  ∀ j, u ≤ j → j < u+r → a (j+1) = a j+3 ∧ b (j+1) = b j*d j ∧
    ∀ q, q.Prime → q ∣ d j → Y < q ∧ a j < 400*q^2

theorem upstream_progressions (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ j, A x s (j+1) ≤ A x s j+3) (hu : ¬ ∃ M, ∀ i, A x s i ≤ M)
    (N Y k r : ℕ) :
    ∃ u ≥ N, N ≤ A x s u ∧
      Progression (A x s) (B x s) (OddProjective.label x s) u r Y k := by
  obtain ⟨D,_,cut⟩ := rich_ascent 3 Y k (r+2) (by decide) (by omega)
  obtain ⟨g,h,all⟩ := upstream_bands hx ho hs rise hu
  obtain ⟨p,l,m,hl,hp,_,blk⟩ := all (N+20*Y+D+300)
  have price : 300*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p (by omega)
  have height := blk.gain
  obtain ⟨v,lv,vm,rich,up⟩ := cut h rise blk.time.le (by omega)
  have climb := (crossing h rise m).climb vm up
  have input := (blk.level (v+1) (by omega) (by omega)).1
  refine ⟨v+1,by omega,by omega,?_,?_⟩
  · intro j hj hj'
    refine ⟨rich _ (by omega) (by omega),blk.three _ (by omega) (by omega),?_⟩
    intro q hq pq qd
    exact blk.avoid j (by omega) (by omega) q pq (by omega) qd
  intro j hj hj'
  have jump := climb.late (j := j) (k := v) le_rfl (by omega) (by omega)
    (blk.three v lv (by omega))
  refine ⟨jump.symm,multiply h (blk.one j (by omega) (by omega)),?_⟩
  intro q pq qd
  have big := blk.rough j (by omega) (by omega) q pq qd
  have lim := (blk.level j (by omega) (by omega)).2
  exact ⟨by omega,by nlinarith only [price,hp,lim,big]⟩

theorem bounded_of_no_progression (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ j, A x s (j+1) ≤ A x s j+3)
    (none : ∀ u ≥ N, N ≤ A x s u →
      ¬ Progression (A x s) (B x s) (OddProjective.label x s) u r Y k) :
    ∃ M, ∀ i, A x s i ≤ M := by
  by_contra hu
  obtain ⟨u,nu,high,prog⟩ := upstream_progressions hx ho hs rise hu N Y k r
  exact none _ nu high prog

/-- No hypothesis on decreases. Only a single fixed length of
uninterrupted rises by three has to be excluded. -/
theorem bounded_of_broken_threes (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ j, A x s (j+1) ≤ A x s j+3)
    (stop : ∀ u ≥ N, N ≤ A x s u → 3 ∣ B x s u →
      ∃ j, u ≤ j ∧ j < u+r ∧ A x s (j+1) ≠ A x s j+3) :
    ∃ M, ∀ i, A x s i ≤ M := by
  by_contra hu
  obtain ⟨u,nu,high,rich,up⟩ := upstream_progressions hx ho hs rise hu N 0 0 r
  obtain ⟨j,hj,hj',ne⟩ := stop u nu high (rich u le_rfl (by omega)).2.1
  exact ne (up j hj hj').1

end OddGreedy.Burn
