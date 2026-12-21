import Ramification

/-! # Binary expansion and the variable binary factors in cycle 1 -/

namespace OddGreedy.PowerTest.Returns
open Wide Sieve OddGreedy.PowerTest.Dyadic
set_option maxHeartbeats 1800000
variable {b : ℕ → ℕ} {i j : ℕ}

def binarySlope (k : ℕ) := [0,1,0,3,0,3,0,1][k]!

lemma binaryTable :
    every (fun k => every (fun x => !(probe 2 2 k 16 x 12) ||
      decide (2^(binarySlope k+1) ∣ 16 ∧ 2^binarySlope k ∣ 2*x+cycle 2 (k+1) ∧
        ¬2^(binarySlope k+1) ∣ 2*x+cycle 2 (k+1))) 16) 8 = true := by decide +kernel

lemma binary_chord (h : Chain (cycle 2) b) (k : ℕ) (hk : k < 8)
    (he : b (8*i+k) ≡ b (8*j+k) [MOD 16]) :
    padicValNat 2 (chord 2 b i j k) = binarySlope k := by
  have hh := every_iff.mp (every_iff.mp binaryTable k hk) _ (Nat.mod_lt (b (8*i+k)) (by decide : 0 < 16))
  have hw := probe_ok (by decide) h (by decide : Nat.Prime 2) (by decide) i k 16 12
  simp only [hw,Bool.not_true,Bool.false_or,decide_eq_true_eq] at hh
  have hx := Nat.mod_modEq (b (8*i+k)) 16
  have hv : 2*(b (8*i+k)%16)+cycle 2 (k+1) ≡ chord 2 b i j k [MOD 16] := by
    rw [two_mul]
    exact (hx.add (hx.trans he)).add_right _
  have hn := (chord_pos (by decide : 2 < 3) b i j k).ne'
  have hd := (pow_dvd_pow 2 (Nat.le_succ (binarySlope k))).trans hh.1
  have hl := (padicValNat_dvd_iff_le hn).mp ((hv.dvd_iff hd).mp hh.2.1)
  have hu : ¬binarySlope k+1 ≤ padicValNat 2 (chord 2 b i j k) :=
    fun hg => hh.2.2 ((hv.dvd_iff hh.1).mpr ((padicValNat_dvd_iff_le hn).mpr hg))
  omega

lemma binary_iff (h : Chain (cycle 2) b) (hij : i < j) (k : ℕ) :
    b (8*i+k) ≡ b (8*j+k) [MOD 16] ↔ 4 ≤ padicValNat 2 (gap b i j k) :=
  (Nat.modEq_iff_dvd' (strict (by decide) h (by omega : 8*i+k < 8*j+k)).le).trans
    (padicValNat_dvd_iff_le (p := 2) (n := 4) (gap_pos (by decide) h hij k).ne')

lemma binary_step (h : Chain (cycle 2) b) (hij : i < j) (k : ℕ) (hk : k < 8)
    (hl : 4 ≤ padicValNat 2 (gap b i j k)) :
    padicValNat 2 (gap b i j k) + binarySlope k =
      padicValNat 2 (gap b i j (k+1)) + padicValNat 2 (cycle 2 k) := by
  rw [← binary_chord h k hk ((binary_iff h hij k).mpr hl)]
  exact valuation (by decide) h hij 2 k

def loss (k : ℕ) := [0,4,3,8,5,6,3,4,3][k]!

lemma loss_exact (h : Chain (cycle 2) b) (hij : i < j) (k : ℕ) (hk : k ≤ 8)
    (hm : ∀ u < k, b (8*i+u) ≡ b (8*j+u) [MOD 16]) :
    padicValNat 2 (gap b i j k) + loss k = level 2 b i j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hh : ∀ k : Fin 8, loss (k.val+1) + binarySlope k = loss k + padicValNat 2 (cycle 2 k) :=
      by decide +kernel
    have ht : loss (k+1) + binarySlope k = loss k + padicValNat 2 (cycle 2 k) := hh ⟨k,hk⟩
    have hs := binary_step h hij k hk ((binary_iff h hij k).mp (hm k (by omega)))
    have := ih (by omega) (fun u hu => hm u (by omega))
    omega

lemma binary_match (h : Chain (cycle 2) b) (hij : i < j) :
    matchBlock 16 b i j ↔ 12 ≤ level 2 b i j := by
  constructor
  · intro hm
    have he := loss_exact h hij 3 (by decide) (fun u hu => hm u (by omega))
    rw [show loss 3 = 8 by decide] at he
    have := (binary_iff h hij 3).mp (hm 3 (by decide))
    omega
  intro hl k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have he := loss_exact h hij k hk.le (fun u hu => ih u hu (by omega))
    have ht : ∀ k : Fin 8, loss k ≤ 8 := by decide +kernel
    have hx : loss k ≤ 8 := ht ⟨k,hk⟩
    exact (binary_iff h hij k).mpr (by omega)

/-- The four odd phases supply respectively 1, 3, 3, 1 digits. -/
theorem binary_gain (h : Chain (cycle 2) b) (hij : i < j) (hm : matchBlock 16 b i j) :
    level 2 b (i+1) (j+1) + 3 = level 2 b i j := by
  have hh := loss_exact h hij 8 le_rfl hm
  simpa only [level,point,Nat.mul_succ,gap,show loss 8 = 3 by decide] using hh

theorem binary_prefix (h : Chain (cycle 2) b) (hij : i < j) (k : ℕ) :
    (∀ u < k+1, matchBlock 16 b (i+u) (j+u)) ↔
      2^(12+3*k) ∣ point b j - point b i := by
  rw [padicValNat_dvd_iff_le (Nat.sub_pos_of_lt (increasing (by decide) h hij)).ne']
  change _ ↔ 12+3*k ≤ level 2 b i j
  induction k generalizing i j with
  | zero => simp [binary_match h hij]
  | succ k ih =>
    constructor
    · intro hm
      have he := binary_gain h hij (hm 0 (by omega))
      have hl := (ih (by omega : i+1 < j+1)).mp (fun u hu => by
        rw [show i+1+u = i+(u+1) by omega,show j+1+u = j+(u+1) by omega]
        exact hm _ (by omega))
      omega
    intro hl
    have hm := (binary_match h hij).mpr (by omega)
    have he := binary_gain h hij hm
    rintro (_|u) hu
    · exact hm
    rw [show i+(u+1) = i+1+u by omega,show j+(u+1) = j+1+u by omega]
    exact (ih (by omega : i+1 < j+1)).mpr (by omega) u (by omega)

lemma simple_binary (h : Chain (cycle 1) b) (hm : matchBlock 4 b i j) {k : ℕ} (hk : k < 8)
    (hc : cycle 1 (k+1) = 20) : padicValNat 2 (chord 1 b i j k) = 1 := by
  have hu := hm k hk
  unfold Nat.ModEq at hu
  have ho := Nat.odd_iff.mp (h.adm (8*i+k)).2.1
  have hs : 2 ∣ chord 1 b i j k ∧ ¬4 ∣ chord 1 b i j k := by rw [chord,hc]; omega
  have hn := (chord_pos (by decide : 1 < 3) b i j k).ne'
  have hl := one_le_padicValNat_of_dvd hn hs.1
  have ht : ¬2 ≤ padicValNat 2 (chord 1 b i j k) := fun he =>
    hs.2 ((padicValNat_dvd_iff_le hn).mpr he)
  omega

lemma deep_binary (h : Chain (cycle 1) b) (hm : matchBlock 4 b i j) {k : ℕ} (hk : k < 8)
    (hc : cycle 1 (k+1) = 34) : 2 ≤ padicValNat 2 (chord 1 b i j k) := by
  have hu := hm k hk
  unfold Nat.ModEq at hu
  have ho := Nat.odd_iff.mp (h.adm (8*i+k)).2.1
  apply (padicValNat_dvd_iff_le (chord_pos (by decide : 1 < 3) b i j k).ne').mp
  rw [chord,hc]
  omega

/-- The dyadic precision on cycle 1 never decreases on matched turns.
The two 34s give variable, independently retained excess valuations. -/
theorem binary_one (h : Chain (cycle 1) b) (hij : i < j) (hm : matchBlock 4 b i j) :
    level 2 b (i+1) (j+1) + 4 =
      level 2 b i j + padicValNat 2 (chord 1 b i j 4) + padicValNat 2 (chord 1 b i j 6) ∧
    2 ≤ padicValNat 2 (chord 1 b i j 4) ∧ 2 ≤ padicValNat 2 (chord 1 b i j 6) := by
  have he := val_turn (by decide) h hij 2
  have ho (k : ℕ) (hc : Odd (cycle 1 (k+1))) : padicValNat 2 (chord 1 b i j k) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    have := Nat.odd_iff.mp (h.adm (8*i+k)).2.1
    have := Nat.odd_iff.mp (h.adm (8*j+k)).2.1
    have := Nat.odd_iff.mp hc
    unfold chord
    omega
  rw [simple_binary h hm (k := 0) (by decide) (by decide),ho 1 (by decide),
    simple_binary h hm (k := 2) (by decide) (by decide),ho 3 (by decide),
    ho 5 (by decide),ho 7 (by decide)] at he
  refine ⟨?_,deep_binary h hm (by decide) (by decide),deep_binary h hm (by decide) (by decide)⟩
  rw [show padicValNat 2 (cycle 1 0) = 0 by decide +kernel,
    show padicValNat 2 (cycle 1 1) = 2 by decide +kernel,
    show padicValNat 2 (cycle 1 2) = 0 by decide +kernel,
    show padicValNat 2 (cycle 1 3) = 2 by decide +kernel,
    show padicValNat 2 (cycle 1 4) = 0 by decide +kernel,
    show padicValNat 2 (cycle 1 5) = 1 by decide +kernel,
    show padicValNat 2 (cycle 1 6) = 0 by decide +kernel,
    show padicValNat 2 (cycle 1 7) = 1 by decide +kernel] at he
  omega

end OddGreedy.PowerTest.Returns
