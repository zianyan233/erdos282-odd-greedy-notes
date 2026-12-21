import Branches
import Legality

/-!
# Exact local metric for the whole jet

At arbitrary primes we give a sufficient initial radius for exact
linearization, including contracting and isometric branches. The sharper
regular-prime prefix law in Local needs no such depth hypothesis.
-/
namespace OddGreedy.PowerTest.Jets
open Box42 Returns OddGreedy.PowerTest.Dyadic
noncomputable section
set_option maxHeartbeats 1600000

def fromTurn (b : ℕ → ℕ) (i k : ℕ) := b (8*i+k)

variable {r i j p : ℕ} {b : ℕ → ℕ}

lemma shifted_path (h : Path (cycle r) b) (i : ℕ) : Path (cycle r) (fromTurn b i) := by
  refine ⟨fun k => ?_,fun k => h.odd _,fun k => ?_,pathLaw h i⟩
  · simpa only [Box42.phase,fromTurn] using h.proper (8*i+k)
  · simpa only [Nat.add_assoc,Box42.phase,fromTurn] using h.div (8*i+k)

lemma exact_secant (hr : r < 5) (h : Chain (cycle r) b) (hij : i < j)
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicValNat p (gap b i j n) + padicValNat p (leading r n) =
    level p b i j + padicValNat p (chords r b i j n) := by
  have hp (k : ℕ) : 0 < chords r b i j k := by
    induction k with
    | zero => exact Nat.one_pos
    | succ k ih => exact Nat.mul_pos ih (chord_pos hr b i j k)
  have he := congrArg (padicValNat p) (product_eq hr h hij n)
  rw [padicValNat.mul (leading_pos hr _).ne' (gap_pos hr h hij _).ne',
    padicValNat.mul (hp n).ne' (gap_pos hr h hij _).ne'] at he
  change _ = padicValNat p (gap b i j 0) + _
  omega

lemma secant_close (hr : r < 5) (h : Chain (cycle r) b) (hij : i < j)
    (p : ℕ) [Fact p.Prime] (n K : ℕ)
    (hh : padicValNat p (leading r n) + K ≤ level p b i j) :
    firstNum r (fromTurn b i) n ≡ chords r b i j n [MOD p^K] := by
  induction n with
  | zero => simp [firstNum,chords,Nat.ModEq]
  | succ n ih =>
    rw [leading,padicValNat.mul (leading_pos hr n).ne' ((properties r hr).1.pos n).ne'] at hh
    have hv := exact_secant hr h hij p n
    have hd := (padicValNat_dvd_iff_le (p := p) (n := K)
      (gap_pos hr h hij n).ne').mpr (by omega)
    have he := (Nat.modEq_iff_dvd' (strict hr h (by omega : 8*i+n < 8*j+n)).le).mpr hd
    rw [first_step,chords]
    apply (ih (by omega)).mul
    rw [slope,two_mul,chord]
    exact (he.add_left _).add_right _

lemma same_val [Fact p.Prime] {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : x ≡ y [MOD p^(padicValNat p x+1)]) : padicValNat p y = padicValNat p x := by
  have hl := (padicValNat_dvd_iff_le hy.ne').mp
    ((he.dvd_iff (pow_dvd_pow p (Nat.le_succ _))).mp (pow_padicValNat_dvd (p := p) (n := x)))
  have hu : ¬ padicValNat p x + 1 ≤ padicValNat p y := fun h =>
    pow_succ_padicValNat_not_dvd hx.ne' ((he.dvd_iff dvd_rfl).mpr
      ((padicValNat_dvd_iff_le hy.ne').mpr h))
  omega

/-- The signed change in precision is exactly the derivative valuation.
In particular equal numerator and denominator valuations give an isometry. -/
theorem metric (hr : r < 5) (h : Chain (cycle r) b) (hij : i < j)
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let L := padicValNat p (leading r n)
    let N := padicValNat p (firstNum r (fromTurn b i) n)
    L + N < level p b i j →
    padicValNat p (gap b i j n) + L = level p b i j + N := by
  intro L N hl
  have hf : 0 < firstNum r (fromTurn b i) n :=
    Finset.prod_pos fun k _ => Nat.add_pos_right _ ((properties r hr).1.pos _)
  have hc : 0 < chords r b i j n := by
    clear hl hf L N
    induction n with
    | zero => exact Nat.one_pos
    | succ n ih => exact Nat.mul_pos ih (chord_pos hr b i j n)
  have he := secant_close hr h hij p n (N+1) (by change L + _ ≤ _; omega)
  exact (exact_secant hr h hij p n).trans (congrArg _ (same_val hf hc he))

theorem isometry (hr : r < 5) (h : Chain (cycle r) b) (hij : i < j)
    (p : ℕ) [Fact p.Prime] (k : ℕ)
    (he : padicValNat p (firstNum r (fromTurn b i) (8*k)) = padicValNat p (leading r (8*k)))
    (hl : 2*padicValNat p (leading r (8*k)) < level p b i j) :
    level p b (i+k) (j+k) = level p b i j := by
  have ht := metric hr h hij p (8*k)
  dsimp only at ht
  rw [he] at ht
  have hv := Nat.add_right_cancel (ht (by omega))
  simpa only [level,gap,point,mul_add] using hv

/-- Both words with all even letters divisible by four have a uniform
binary expansion factor, valid on the shallow matched cylinders. -/
theorem binary_04 (hr : r = 0 ∨ r = 4) (h : Chain (cycle r) b) (hij : i < j)
    (hm : matchBlock 4 b i j) :
    level 2 b (i+1) (j+1) + (if r = 0 then 10 else 9) = level 2 b i j := by
  have hb : r < 5 := by omega
  have hu (k : ℕ) (hk : k < 8) : padicValNat 2 (chord r b i j k) = k%2 := by
    have ht : ∀ k : Fin 8, (k.val%2 = 0 → cycle r (k.val+1)%2 = 1) ∧
        (k.val%2 = 1 → cycle r (k.val+1)%4 = 0) := by
      rcases hr with rfl|rfl <;> decide +kernel
    have hc := ht ⟨k,hk⟩
    dsimp only at hc
    have hm' : b (8*i+k)%4 = b (8*j+k)%4 := hm k hk
    have := Nat.odd_iff.mp (h.adm (8*i+k)).2.1
    have := Nat.odd_iff.mp (h.adm (8*j+k)).2.1
    by_cases he : k%2 = 0
    · rw [he]
      apply padicValNat.eq_zero_of_not_dvd
      unfold chord
      omega
    have hz : k%2 = 1 := by omega
    rw [hz]
    have hn := (chord_pos hb b i j k).ne'
    have hv : 2 ∣ chord r b i j k ∧ ¬4 ∣ chord r b i j k := by unfold chord; omega
    have hl := one_le_padicValNat_of_dvd hn hv.1
    have hh : ¬ 2 ≤ padicValNat 2 (chord r b i j k) :=
      fun hh => hv.2 ((padicValNat_dvd_iff_le hn).mpr hh)
    omega
  have hc : padicValNat 2 (chords r b i j 8) = 4 := by
    have hs (k : ℕ) (hk : k ≤ 8) : padicValNat 2 (chords r b i j k) = k/2 ∧
        0 < chords r b i j k := by
      induction k with
      | zero => exact ⟨by simp [chords],Nat.one_pos⟩
      | succ k ih =>
        obtain ⟨hv,hp⟩ := ih (by omega)
        have hp' := chord_pos hb b i j k
        rw [chords,padicValNat.mul hp.ne' hp'.ne',hv,hu k hk]
        exact ⟨by omega,Nat.mul_pos hp hp'⟩
    exact (hs 8 le_rfl).1
  have he := exact_secant hb h hij 2 8
  have ht : padicValNat 2 (leading r 8) = (if r = 0 then 10 else 9)+4 := by
    rcases hr with rfl|rfl <;> decide +kernel
  rw [hc,ht] at he
  have hh : level 2 b (i+1) (j+1) = padicValNat 2 (gap b i j 8) := by
    simp only [level,gap,point,Nat.mul_succ]
  omega

end
end OddGreedy.PowerTest.Jets
