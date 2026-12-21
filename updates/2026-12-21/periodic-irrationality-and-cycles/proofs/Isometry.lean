import Binary

/-!
# Eventual isometries at 2 on cycle 1 and 23 on cycle 2

A small number of residue transitions suffice to locate each pair of
returns in a region with constant chord valuations.
-/

namespace OddGreedy.PowerTest.Returns
open Wide OddGreedy.PowerTest.Dyadic
set_option maxHeartbeats 2000000

variable {r i j : ℕ} {b : ℕ → ℕ}

/-- Each pair is (precision, residue). An unverified transition
returns precision 1 which conveys no information. -/
def roll (r p m x : ℕ) : ℕ → ℕ × ℕ
  | 0 => (m,x)
  | k+1 =>
    let z := roll r p m x k
    let a := cycle r k
    let c := cycle r (k+1)
    let M := z.1 * Nat.gcd z.1 (2*z.2+c)
    let d := Nat.gcd M a
    let y := (inverse p a d * (z.2*(z.2+c))/d)%(M/d)
    if 0 < M ∧ z.2*(z.2+c) ≡ a*y [MOD M] then (M/d,y) else (1,0)

abbrev Reads (z : ℕ × ℕ) (m x : ℕ) := m ∣ z.1 ∧ z.2 ≡ x [MOD m]

lemma roll_ok (h : Chain (cycle r) b) {m x : ℕ} (he : point b i ≡ x [MOD m])
    (p k : ℕ) : b (8*i+k) ≡ (roll r p m x k).2 [MOD (roll r p m x k).1] := by
  induction k with
  | zero => exact he
  | succ k ih =>
    rw [roll]
    split
    · rename_i hv
      apply Nat.ModEq.cancel_left_div_gcd hv.1
      rw [law h]
      exact (precision ih.symm).symm.trans hv.2
    simp [Nat.ModEq,Nat.mod_one]

lemma read_ok (h : Chain (cycle r) b) {m x p k q y : ℕ}
    (he : point b i ≡ x [MOD m]) (hv : Reads (roll r p m x k) q y) :
    b (8*i+k) ≡ y [MOD q] := ((roll_ok h he p k).of_dvd hv.1).trans hv.2

lemma return_ok (h : Chain (cycle r) b) {m x p q y : ℕ}
    (he : point b i ≡ x [MOD m]) (hv : Reads (roll r p m x 8) q y) :
    point b (i+1) ≡ y [MOD q] := by
  rw [point,Nat.mul_succ]
  exact read_ok h he hv

def digit23 (b : ℕ → ℕ) (i : ℕ) := point b i % 529 / 23
def next23 (x : ℕ) := (2*x*x+22*x+3)%23
def critical23 (x : ℕ) := (398+460*x)%529
def four23 (x : ℕ) := next23 (next23 (next23 (next23 x)))

lemma digit_bound (b : ℕ → ℕ) (i : ℕ) : digit23 b i < 23 := by unfold digit23; omega

set_option maxHeartbeats 0 in
lemma check23 : ∀ x : Fin 23,
    Reads (roll 2 23 529 (1+23*x.val) 8) 529 (1+23*next23 x) ∧
    Reads (roll 2 23 529 (1+23*x.val) 1) 529 (critical23 x) := by decide +kernel

theorem step23 (h : Chain (cycle 2) b) (hi : 1 ≤ i) :
    digit23 b (i+1) = next23 (digit23 b i) ∧
      b (8*i+1) ≡ critical23 (digit23 b i) [MOD 529] := by
  have hh : point b i ≡ 1 [MOD 23] := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact (ramified23 h u).2.2.2.2.2.2.2
  have he : point b i ≡ 1+23*digit23 b i [MOD 529] := by
    unfold Nat.ModEq digit23 at *
    omega
  have hv := check23 ⟨_,digit_bound b i⟩
  refine ⟨?_,read_ok h he hv.2⟩
  have hn : point b (i+1) ≡ 1+23*next23 (digit23 b i) [MOD 529] := return_ok h he hv.1
  unfold Nat.ModEq next23 digit23 at *
  omega

lemma after_four (h : Chain (cycle 2) b) (hi : 1 ≤ i) :
    digit23 b (i+4) = four23 (digit23 b i) := by
  unfold four23
  rw [(step23 h (show 1 ≤ i+3 by omega)).1,(step23 h (show 1 ≤ i+2 by omega)).1,
      (step23 h (show 1 ≤ i+1 by omega)).1,(step23 h hi).1]

theorem digits_period_three (h : Chain (cycle 2) b) (hi : 5 ≤ i) :
    digit23 b (i+3) = digit23 b i := by
  obtain ⟨k,hk⟩ : ∃ k, 1 ≤ k ∧ i = k+4 := ⟨i-4,by omega⟩
  rw [hk.2,(step23 h (show 1 ≤ k+4+2 by omega)).1,(step23 h (show 1 ≤ k+4+1 by omega)).1,
    (step23 h (show 1 ≤ k+4 by omega)).1,after_four h hk.1]
  have hh : ∀ x : Fin 23, next23 (next23 (next23 (four23 x))) = four23 x := by decide +kernel
  exact hh ⟨_,digit_bound _ _⟩

lemma exclude23 (h : Chain (cycle 2) b) (hi : 5 ≤ i) (hj : 5 ≤ j) :
    ¬529 ∣ chord 2 b i j 1 := by
  have hv : ∀ x y : Fin 23, ¬529 ∣ critical23 (four23 x)+critical23 (four23 y)+32 :=
    by decide +kernel
  have he (l : ℕ) (hl : 5 ≤ l) :
      b (8*l+1) ≡ critical23 (four23 (digit23 b (l-4))) [MOD 529] := by
    rw [← after_four h (show 1 ≤ l-4 by omega),Nat.sub_add_cancel (by omega)]
    exact (step23 h (by omega : 1 ≤ l)).2
  exact fun hd => hv ⟨_,digit_bound b (i-4)⟩ ⟨_,digit_bound b (j-4)⟩
    (((((he i hi).add (he j hj)).add_right 32).dvd_iff dvd_rfl).mp hd)

/-- At every starting turn from 5 onwards, the 23-adic metric is
preserved exactly, both on returns and across phase 6. -/
theorem isometry23 (h : Chain (cycle 2) b) (hi : 5 ≤ i) (hij : i < j) :
    level 23 b (i+1) (j+1) = level 23 b i j ∧
    padicValNat 23 (gap b i j 6) = level 23 b i j := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  obtain ⟨hl,he⟩ := gain23 h (by omega) hij
  have hu : ¬2 ≤ padicValNat 23 (chord 2 b i j 1) :=
    fun hv => exclude23 h hi (by omega) ((padicValNat_dvd_iff_le
      (chord_pos (by decide : 2 < 3) b i j 1).ne').mpr hv)
  have h₆ := valuation (by decide) h hij 23 6
  have h₇ := valuation (by decide) h hij 23 7
  have hh := unit23 h (by omega : 0 < i) (by omega : 0 < j)
  rw [hh 6 (by decide) (by decide),show padicValNat 23 (cycle 2 6) = 0 by decide +kernel] at h₆
  rw [hh 7 (by decide) (by decide),show padicValNat 23 (cycle 2 7) = 0 by decide +kernel] at h₇
  rw [show 6+1 = (7:ℕ) by decide] at h₆
  rw [show 7+1 = (8:ℕ) by decide] at h₇
  have h₈ : level 23 b (i+1) (j+1) = padicValNat 23 (gap b i j 8) := by
    simp only [level,point,gap,Nat.mul_succ]
  omega

def fixedBits (k : ℕ) := [5,7,5,1,1,1,5,3][k]!

set_option maxHeartbeats 0 in
theorem fixed32 (h : Chain (cycle 1) b) (hi : 2 ≤ i) :
    point b i ≡ 13 [MOD 32] ∧ ∀ k < 8, b (8*i+k) ≡ fixedBits k [MOD 8] := by
  have ht : ∀ x : Fin 32, x.val%2 = 1 →
      Reads (roll 1 2 32 x 8) 32 11 ∨ Reads (roll 1 2 32 x 8) 32 13 := by decide +kernel
  have hw : ∀ x : Fin 32, x.val = 11 ∨ x.val = 13 →
      Reads (roll 1 2 32 x 8) 32 13 := by decide +kernel
  have hb : ∀ k : Fin 8, Reads (roll 1 2 32 13 k) 8 (fixedBits k) := by decide +kernel
  obtain ⟨u,hu⟩ : ∃ u, i = u+1+1 := ⟨i-2,by omega⟩
  subst i
  have he : point b u ≡ point b u%32 [MOD 32] := (Nat.mod_modEq _ _).symm
  have ho : point b u%2 = 1 := Nat.odd_iff.mp (h.adm _).2.1
  have he' : point b (u+1) ≡ 11 [MOD 32] ∨ point b (u+1) ≡ 13 [MOD 32] := by
    rcases ht ⟨_,Nat.mod_lt (point b u) (by decide)⟩ (by dsimp; omega) with hv|hv
    · exact .inl (return_ok h he hv)
    exact .inr (return_ok h he hv)
  have he'' : point b (u+1+1) ≡ 13 [MOD 32] := by
    apply return_ok h (Nat.mod_modEq (point b (u+1)) 32).symm
      (hw ⟨_,Nat.mod_lt _ (by decide)⟩ ?_)
    unfold Nat.ModEq at he'
    dsimp
    omega
  exact ⟨he'',fun k hk => read_ok h he'' (hb ⟨k,hk⟩)⟩

theorem isometry2 (h : Chain (cycle 1) b) (hi : 2 ≤ i) (hij : i < j) :
    level 2 b (i+1) (j+1) = level 2 b i j := by
  have ha := (fixed32 h hi).2
  have hb := (fixed32 h (show 2 ≤ j by omega)).2
  have hm : matchBlock 4 b i j :=
    fun k hk => ((ha k hk).trans (hb k hk).symm).of_dvd (by decide)
  obtain ⟨he,h₄,h₆⟩ := binary_one h hij hm
  have hu (k) (hk : k < 8) (hc : cycle 1 (k+1) = 34) (hf : ¬8 ∣ fixedBits k+fixedBits k+34) :
      ¬3 ≤ padicValNat 2 (chord 1 b i j k) := by
    intro ht
    have hd := (padicValNat_dvd_iff_le (chord_pos (by decide : 1 < 3) b i j k).ne').mpr ht
    rw [chord,hc] at hd
    exact hf (((((ha k hk).add (hb k hk)).add_right 34).dvd_iff dvd_rfl).mp hd)
  have := hu 4 (by decide) (by decide) (by decide)
  have := hu 6 (by decide) (by decide) (by decide)
  omega

end OddGreedy.PowerTest.Returns
