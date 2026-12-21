import Metric

/-!
# Local slopes on the two additional cycles

On word 4 there is simultaneous expansion at 2, 3 and 37 and strict
contraction at 5 and 7. The latter statements do not require matched
inputs after the first three turns. On word 3 we retain both exceptional
dyadic valuations.
-/
namespace OddGreedy.PowerTest.Jets
open Box42 Returns Sieve OddGreedy.PowerTest.Dyadic
set_option maxHeartbeats 2500000
variable {i j k p : ℕ} {b : ℕ → ℕ}

set_option maxHeartbeats 0 in
theorem settled (h : Chain (cycle 4) b) (hi : 3 ≤ i) :
    point b i ≡ 396 [MOD 625] ∧ point b i ≡ 257 [MOD 2401] := by
  obtain ⟨n,rfl⟩ : ∃ n, i = n+1+1+1 := ⟨i-3,by omega⟩
  have ht : every (fun x => !probe 4 5 0 125 x 16 ||
      decide (Reads (roll 4 5 125 x 8) 125 21 ∨ Reads (roll 4 5 125 x 8) 125 46)) 125 = true :=
    by decide +kernel
  have hv : every (fun x => !probe 4 7 0 49 x 16 ||
      decide (Reads (roll 4 7 49 x 8) 49 12)) 49 = true := by decide +kernel
  have h₅ := every_iff.mp ht _ (Nat.mod_lt (point b n) (by decide))
  have h₇ := every_iff.mp hv _ (Nat.mod_lt (point b n) (by decide))
  have hp : probe 4 5 0 125 (point b n%125) 16 = true :=
    probe_ok (by decide) h (by decide : Nat.Prime 5) (by decide) n 0 125 16
  have hq : probe 4 7 0 49 (point b n%49) 16 = true :=
    probe_ok (by decide) h (by decide : Nat.Prime 7) (by decide) n 0 49 16
  simp only [hp,Bool.not_true,Bool.false_or,decide_eq_true_eq] at h₅
  simp only [hq,Bool.not_true,Bool.false_or,decide_eq_true_eq] at h₇
  have hx : point b (n+1+1) ≡ 21 [MOD 125] := by
    rcases h₅ with h₅ | h₅
    · exact return_ok (p := 5) h (return_ok h (Nat.mod_modEq _ _).symm h₅) (by decide +kernel)
    · exact return_ok (p := 5) h (return_ok h (Nat.mod_modEq _ _).symm h₅) (by decide +kernel)
  have hy : point b (n+1+1) ≡ 257 [MOD 343] :=
    return_ok (p := 7) h (return_ok h (Nat.mod_modEq _ _).symm h₇) (by decide +kernel)
  exact ⟨return_ok (p := 5) h hx (by decide +kernel),return_ok (p := 7) h hy (by decide +kernel)⟩

def fixedSlope (p k : ℕ) :=
  if p = 3 then (if k = 3 ∨ k = 6 then 1 else 0)
  else if k = 2 then 2 else if k = (if p = 5 then 6 else 7) then 1 else 0

def fixedRoll (p k : ℕ) :=
  if p = 5 then roll 4 5 625 396 k else roll 4 7 2401 257 k

lemma fixed_read (h : Chain (cycle 4) b) (hi : 3 ≤ i) (hp : p = 5 ∨ p = 7) (k : ℕ) :
    b (8*i+k) ≡ (fixedRoll p k).2 [MOD (fixedRoll p k).1] := by
  rcases hp with rfl|rfl
  · exact roll_ok h (settled h hi).1 5 k
  · exact roll_ok h (settled h hi).2 7 k

set_option maxHeartbeats 0 in
lemma fixed_chord (h : Chain (cycle 4) b) (hi : 3 ≤ i) (hj : 3 ≤ j)
    (hp : p = 5 ∨ p = 7) (k : ℕ) (hk : k < 8) :
    padicValNat p (chord 4 b i j k) = fixedSlope p k := by
  let : Fact p.Prime := ⟨by rcases hp with rfl|rfl <;> decide⟩
  have ht : ∀ k : Fin 8, let s := fixedRoll p k
      let u := 2*s.2+cycle 4 (k.val+1)
      padicValNat p u = fixedSlope p k ∧ p^(fixedSlope p k+1) ∣ s.1 := by
    rcases hp with rfl|rfl <;> decide +kernel
  obtain ⟨hv,hd⟩ := ht ⟨k,hk⟩
  have he := ((fixed_read h hi hp k).symm.add (fixed_read h hj hp k).symm).add_right (cycle 4 (k+1))
  rw [← two_mul] at he
  apply Eq.trans _ hv
  apply same_val (Nat.add_pos_right _ ((properties 4 (by decide)).1.pos _))
    (chord_pos (by decide) _ _ _ _)
  rw [hv]
  exact he.of_dvd hd

lemma match_three (h : Chain (cycle 4) b) (hm : matchBlock 9 b i j)
    (k : ℕ) (hk : k < 8) : padicValNat 3 (chord 4 b i j k) = fixedSlope 3 k := by
  have ht : every (fun k => every (fun x => !probe 4 3 k 9 x 16 ||
      decide (0 < 2*x+cycle 4 (k+1) ∧ padicValNat 3 (2*x+cycle 4 (k+1)) = fixedSlope 3 k ∧
        3^(fixedSlope 3 k+1) ∣ 9)) 9) 8 = true := by decide +kernel
  have hh := every_iff.mp (every_iff.mp ht k hk) _ (Nat.mod_lt (b (8*i+k)) (by decide))
  have hw := probe_ok (by decide) h (by decide : Nat.Prime 3) (by decide) i k 9 16
  simp only [hw,Bool.not_true,Bool.false_or,decide_eq_true_eq] at hh
  have hx := Nat.mod_modEq (b (8*i+k)) 9
  have he := (hx.add (hx.trans (hm k hk))).add_right (cycle 4 (k+1))
  rw [← two_mul] at he
  apply Eq.trans _ hh.2.1
  apply same_val hh.1 (chord_pos (by decide) _ _ _ _)
  rw [hh.2.1]
  exact he.of_dvd hh.2.2

lemma sum_fixed (hp : p = 3 ∨ p = 5 ∨ p = 7)
    (hv : ∀ k < 8, padicValNat p (chord 4 b i j k) = fixedSlope p k) :
    padicValNat p (chords 4 b i j 8) = if p = 3 then 2 else 3 := by
  let : Fact p.Prime := ⟨by rcases hp with rfl|rfl|rfl <;> decide⟩
  have hc (k) (hk : k ≤ 8) : 0 < chords 4 b i j k ∧
      padicValNat p (chords 4 b i j k) = ∑ u ∈ Finset.range k, fixedSlope p u := by
    induction k with
    | zero => simp [chords]
    | succ k ih =>
      obtain ⟨hl,he⟩ := ih (by omega)
      have ht := chord_pos (by decide : 4 < 5) b i j k
      rw [chords,padicValNat.mul hl.ne' ht.ne',he,hv k hk,Finset.sum_range_succ]
      exact ⟨Nat.mul_pos hl ht,rfl⟩
  rw [(hc 8 le_rfl).2]
  rcases hp with rfl|rfl|rfl <;> decide +kernel

theorem fourth (h : Chain (cycle 4) b) (hij : i < j) :
    (matchBlock 4 b i j → level 2 b (i+1) (j+1) + 9 = level 2 b i j) ∧
    (matchBlock 9 b i j → level 3 b (i+1) (j+1) + 4 = level 3 b i j) ∧
    (3 ≤ i → level 5 b (i+1) (j+1) = level 5 b i j + 1 ∧
             level 7 b (i+1) (j+1) = level 7 b i j + 2) := by
  refine ⟨binary_04 (.inr rfl) h hij,?_,?_⟩
  · intro hm
    have ht := exact_secant (by decide) h hij 3 8
    rw [sum_fixed (.inl rfl) (match_three h hm),
      show padicValNat 3 (leading 4 8) = 6 by decide +kernel,if_pos rfl] at ht
    have he : level 3 b (i+1) (j+1) = padicValNat 3 (gap b i j 8) := by simp [level,gap,point,Nat.mul_succ]
    omega
  intro hi
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have solve (p) [Fact p.Prime] (hp : p = 5 ∨ p = 7) :
      level p b (i+1) (j+1) + padicValNat p (leading 4 8) = level p b i j + 3 := by
    have ht := exact_secant (by decide) h hij p 8
    rw [sum_fixed (.inr hp) (fixed_chord h hi (by omega : 3 ≤ j) hp),if_neg (by omega : p ≠ 3)] at ht
    simpa only [level,gap,point,Nat.mul_succ] using ht
  have h₅ := solve 5 (.inl rfl)
  have h₇ := solve 7 (.inr rfl)
  rw [show padicValNat 5 (leading 4 8) = 2 by decide +kernel] at h₅
  rw [show padicValNat 7 (leading 4 8) = 1 by decide +kernel] at h₇
  omega

theorem third (h : Chain (cycle 3) b) (hij : i < j) (hm : matchBlock 4 b i j) :
    level 2 b (i+1) (j+1) + 5 =
      level 2 b i j + padicValNat 2 (chord 3 b i j 4) + padicValNat 2 (chord 3 b i j 6) ∧
    2 ≤ padicValNat 2 (chord 3 b i j 4) ∧ 2 ≤ padicValNat 2 (chord 3 b i j 6) := by
  have ho (k) (hc : Odd (cycle 3 (k+1))) : padicValNat 2 (chord 3 b i j k) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    have := Nat.odd_iff.mp (h.adm (8*i+k)).2.1
    have := Nat.odd_iff.mp (h.adm (8*j+k)).2.1
    have := Nat.odd_iff.mp hc
    unfold chord
    omega
  have hs (k) (hk : k < 8) (hc : cycle 3 (k+1)%4 = 0) : padicValNat 2 (chord 3 b i j k) = 1 := by
    have hu := hm k hk
    unfold Nat.ModEq at hu
    have := Nat.odd_iff.mp (h.adm (8*i+k)).2.1
    have hd : 2 ∣ chord 3 b i j k ∧ ¬4 ∣ chord 3 b i j k := by unfold chord; omega
    have hn := (chord_pos (by decide : 3 < 5) b i j k).ne'
    have := one_le_padicValNat_of_dvd hn hd.1
    have hh : ¬2 ≤ padicValNat 2 (chord 3 b i j k) := fun he =>
      hd.2 ((padicValNat_dvd_iff_le hn).mpr he)
    omega
  have hd (k) (hk : k < 8) (hc : cycle 3 (k+1) = 30) : 2 ≤ padicValNat 2 (chord 3 b i j k) := by
    have hu := hm k hk
    unfold Nat.ModEq at hu
    have := Nat.odd_iff.mp (h.adm (8*i+k)).2.1
    apply (padicValNat_dvd_iff_le (chord_pos (by decide : 3 < 5) b i j k).ne').mp
    rw [chord,hc]
    omega
  refine ⟨?_,hd 4 (by decide) (by decide),hd 6 (by decide) (by decide)⟩
  have he := val_turn (by decide) h hij 2
  rw [hs 0 (by decide) (by decide),hs 2 (by decide) (by decide),
      ho 1 (by decide),ho 3 (by decide),ho 5 (by decide),ho 7 (by decide),
      show padicValNat 2 (cycle 3 0) = 0 by decide +kernel,
      show padicValNat 2 (cycle 3 1) = 3 by decide +kernel,
      show padicValNat 2 (cycle 3 2) = 0 by decide +kernel,
      show padicValNat 2 (cycle 3 3) = 2 by decide +kernel,
      show padicValNat 2 (cycle 3 4) = 0 by decide +kernel,
      show padicValNat 2 (cycle 3 5) = 1 by decide +kernel,
      show padicValNat 2 (cycle 3 6) = 0 by decide +kernel,
      show padicValNat 2 (cycle 3 7) = 1 by decide +kernel] at he
  omega

end OddGreedy.PowerTest.Jets
