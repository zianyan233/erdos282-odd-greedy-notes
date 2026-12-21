import Local

/-! Extended from ref-lane1-cycles. -/

/-
# Exact laws at the remaining primes

In cycle 2 the 23-critical step is at phase 1. It supplies a digit
before division at phase 5 and forces the phase-6 input. The 17-critical
step at phase 7 has a different location relative to the division.
-/

namespace OddGreedy.PowerTest.Returns
open Box42 Sieve OddGreedy.PowerTest.Dyadic
set_option maxHeartbeats 1800000
variable {b : ℕ → ℕ} {i j p r : ℕ}

lemma advance (h : Chain (cycle 2) b) {k m x : ℕ} (he : b (8*i+k) ≡ x [MOD m])
    (y n : ℕ) (M : ℕ) (hm : 0 < M)
    (hd : M ∣ m * Nat.gcd m (2*x+cycle 2 (k+1)))
    (hy : x*(x+cycle 2 (k+1)) ≡ cycle 2 k*y [MOD M])
    (hn : M / Nat.gcd M (cycle 2 k) = n) :
    b (8*i+(k+1)) ≡ y [MOD n] := by
  subst n
  apply Nat.ModEq.cancel_left_div_gcd hm
  rw [law h]
  exact ((precision he.symm).of_dvd hd).symm.trans hy

lemma input23 (h : Chain (cycle 2) b) (i : ℕ) :
    b (8*i+1) ≡ 7 [MOD 23] := by
  have hv : every (fun x => !(probe 2 23 1 23 x 16) || x == 7) 23 = true := by decide +kernel
  have hh := every_iff.mp hv _ (Nat.mod_lt (b (8*i+1)) (by decide : 0 < 23))
  have hw := probe_ok (by decide) h (by decide : Nat.Prime 23) (by decide) i 1 23 16
  simp only [hw,Bool.not_true,Bool.false_or,beq_iff_eq] at hh
  exact hh

/-- The critical input fixes two digits through phase 5. -/
theorem ramified23 (h : Chain (cycle 2) b) (i : ℕ) :
    b (8*i+1) ≡ 7 [MOD 23] ∧ b (8*i+2) ≡ 432 [MOD 529] ∧
    b (8*i+3) ≡ 140 [MOD 529] ∧ b (8*i+4) ≡ 17 [MOD 529] ∧
    b (8*i+5) ≡ 311 [MOD 529] ∧ b (8*i+6) ≡ 19 [MOD 23] ∧
    b (8*i+7) ≡ 16 [MOD 23] ∧ point b (i+1) ≡ 1 [MOD 23] := by
  have h₁ := input23 h i
  have h₂ := advance h h₁ 432 529 529 (by decide) (by decide) (by decide) (by decide)
  have h₃ := advance h h₂ 140 529 529 (by decide) (by decide) (by decide) (by decide)
  have h₄ := advance h h₃ 17 529 529 (by decide) (by decide) (by decide) (by decide)
  have h₅ := advance h h₄ 311 529 529 (by decide) (by decide) (by decide) (by decide)
  have h₆ := advance h h₅ 19 23 529 (by decide) (by decide) (by decide) (by decide)
  have h₇ := advance h h₆ 16 23 23 (by decide) (by decide) (by decide) (by decide)
  have h₈ := advance h h₇ 1 23 23 (by decide) (by decide) (by decide) (by decide)
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,?_⟩
  rw [point,Nat.mul_succ]
  exact h₈

lemma unit23 (h : Chain (cycle 2) b) (hi : 0 < i) (hj : 0 < j) (k : ℕ)
    (hk : k < 8) (hne : k ≠ 1) :
    padicValNat 23 (chord 2 b i j k) = 0 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have h₀ := (ramified23 h u).2.2.2.2.2.2.2
  have h₁ := (ramified23 h v).2.2.2.2.2.2.2
  obtain ⟨_,a₂,a₃,a₄,a₅,a₆,a₇,_⟩ := ramified23 h (u+1)
  obtain ⟨_,b₂,b₃,b₄,b₅,b₆,b₇,_⟩ := ramified23 h (v+1)
  apply padicValNat.eq_zero_of_not_dvd
  unfold point at h₀ h₁
  unfold chord
  interval_cases k
  · change ¬ 23 ∣ b (8*(u+1))+b (8*(v+1))+19
    exact fun he => (by decide : ¬23 ∣ 1+1+19) ((((h₀.add h₁).add_right 19).dvd_iff dvd_rfl).mp he)
  · omega
  · exact fun he => (by decide : ¬23 ∣ 432+432+29)
      ((((a₂.add b₂).add_right _).dvd_iff (by decide : 23 ∣ 529)).mp he)
  · exact fun he => (by decide : ¬23 ∣ 140+140+26)
      ((((a₃.add b₃).add_right _).dvd_iff (by decide : 23 ∣ 529)).mp he)
  · exact fun he => (by decide : ¬23 ∣ 17+17+23)
      ((((a₄.add b₄).add_right _).dvd_iff (by decide : 23 ∣ 529)).mp he)
  · exact fun he => (by decide : ¬23 ∣ 311+311+34)
      ((((a₅.add b₅).add_right _).dvd_iff (by decide : 23 ∣ 529)).mp he)
  · exact fun he => (by decide : ¬23 ∣ 19+19+29)
      ((((a₆.add b₆).add_right _).dvd_iff dvd_rfl).mp he)
  · exact fun he => (by decide : ¬23 ∣ 16+16+16)
      ((((a₇.add b₇).add_right _).dvd_iff dvd_rfl).mp he)

lemma unit17 (h : Chain (cycle 2) b) (hm : matchBlock 17 b i j) (k : ℕ) (hk : k < 7) :
    padicValNat 17 (chord 2 b i j k) = 0 := by
  have ht : every (fun k => every (fun x =>
    (2*x+cycle 2 (k+1))%17 != 0 || !(probe 2 17 k 17 x 16)) 17) 7 = true := by decide +kernel
  have hh := every_iff.mp (every_iff.mp ht k hk) _ (Nat.mod_lt (b (8*i+k)) (by decide : 0 < 17))
  have hw := probe_ok (by decide) h (by decide : Nat.Prime 17) (by decide) i k 17 16
  simp only [hw,Bool.not_true,Bool.or_false,bne_iff_ne] at hh
  have hx := Nat.mod_modEq (b (8*i+k)) 17
  have he := (hx.add (hx.trans (hm k (by omega)))).add_right (cycle 2 (k+1))
  rw [two_mul] at hh
  exact padicValNat.eq_zero_of_not_dvd fun hd =>
    hh (Nat.mod_eq_zero_of_dvd ((he.dvd_iff dvd_rfl).mpr hd))

lemma phaseSeven17 (h : Chain (cycle 2) b) (i : ℕ) :
    b (8*i+7)%17 = 3 ∨ b (8*i+7)%17 = 9 ∨ b (8*i+7)%17 = 15 := by
  have hv : every (fun x => !(probe 2 17 7 17 x 16) ||
    (x == 3 || x == 9 || x == 15)) 17 = true := by decide +kernel
  have hh := every_iff.mp hv _ (Nat.mod_lt (b (8*i+7)) (by decide : 0 < 17))
  have hw := probe_ok (by decide) h (by decide : Nat.Prime 17) (by decide) i 7 17 16
  simpa only [hw,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq,or_assoc] using hh

lemma gap_pos (hr : r < 5) (h : Chain (cycle r) b) (hij : i < j) (k : ℕ) :
    0 < gap b i j k := Nat.sub_pos_of_lt (strict hr h (by omega))

lemma chord_pos (hr : r < 5) (b : ℕ → ℕ) (i j k : ℕ) : 0 < chord r b i j k :=
  Nat.add_pos_right _ ((properties r hr).1.pos _)

lemma valuation (hr : r < 5) (h : Chain (cycle r) b) (hij : i < j)
    (p : ℕ) [Fact p.Prime] (k : ℕ) :
    padicValNat p (gap b i j k) + padicValNat p (chord r b i j k) =
    padicValNat p (gap b i j (k+1)) + padicValNat p (cycle r k) := by
  have he := congrArg (padicValNat p) (secant_eq hr h hij k)
  rw [padicValNat.mul ((properties r hr).1.pos _).ne' (gap_pos hr h hij _).ne',
    padicValNat.mul (chord_pos hr b i j k).ne' (gap_pos hr h hij _).ne'] at he
  omega

def level (p : ℕ) (b : ℕ → ℕ) (i j : ℕ) := padicValNat p (point b j - point b i)

lemma val_turn (hr : r < 5) (h : Chain (cycle r) b) (hij : i < j)
    (p : ℕ) [Fact p.Prime] :
    level p b i j + padicValNat p (chord r b i j 0) + padicValNat p (chord r b i j 1) +
      padicValNat p (chord r b i j 2) + padicValNat p (chord r b i j 3) +
      padicValNat p (chord r b i j 4) + padicValNat p (chord r b i j 5) +
      padicValNat p (chord r b i j 6) + padicValNat p (chord r b i j 7) =
    level p b (i+1) (j+1) + padicValNat p (cycle r 0) + padicValNat p (cycle r 1) +
      padicValNat p (cycle r 2) + padicValNat p (cycle r 3) + padicValNat p (cycle r 4) +
      padicValNat p (cycle r 5) + padicValNat p (cycle r 6) + padicValNat p (cycle r 7) := by
  have hv := valuation hr h hij p
  have h₀ : level p b i j = padicValNat p (gap b i j 0) := rfl
  have h₈ : level p b (i+1) (j+1) = padicValNat p (gap b i j 8) := by
    simp only [level,point,gap,Nat.mul_succ]
  rw [h₀,h₈]
  linear_combination (norm := ring) hv 0 + hv 1 + hv 2 + hv 3 + hv 4 + hv 5 + hv 6 + hv 7

/-- A nondecreasing 23-adic precision with exactly the excess of the
phase-1 chord valuation over one. -/
theorem gain23 (h : Chain (cycle 2) b) (hi : 0 < i) (hij : i < j) :
    1 ≤ padicValNat 23 (chord 2 b i j 1) ∧
    level 23 b (i+1) (j+1) + 1 = level 23 b i j + padicValNat 23 (chord 2 b i j 1) := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hh := unit23 h hi (hi.trans hij)
  have he := val_turn (by decide) h hij 23
  rw [hh 0 (by decide) (by decide),hh 2 (by decide) (by decide),hh 3 (by decide) (by decide),
      hh 4 (by decide) (by decide),hh 5 (by decide) (by decide),hh 6 (by decide) (by decide),
      hh 7 (by decide) (by decide)] at he
  constructor
  · apply one_le_padicValNat_of_dvd (chord_pos (by decide : 2 < 5) b i j 1).ne'
    exact ((((input23 h i).add (input23 h j)).add_right 32).dvd_iff dvd_rfl).mpr (by decide)
  rw [show padicValNat 23 (cycle 2 0) = 0 by decide +kernel,
    show padicValNat 23 (cycle 2 1) = 0 by decide +kernel,
    show padicValNat 23 (cycle 2 2) = 0 by decide +kernel,
    show padicValNat 23 (cycle 2 3) = 0 by decide +kernel,
    show padicValNat 23 (cycle 2 4) = 0 by decide +kernel,
    show padicValNat 23 (cycle 2 5) = 1 by decide +kernel,
    show padicValNat 23 (cycle 2 6) = 0 by decide +kernel,
    show padicValNat 23 (cycle 2 7) = 0 by decide +kernel] at he
  simp only [add_zero] at he
  exact he.symm

theorem gain17 (h : Chain (cycle 2) b) (hij : i < j) (hm : matchBlock 17 b i j) :
    level 17 b (i+1) (j+1) + 1 = level 17 b i j + padicValNat 17 (chord 2 b i j 7) ∧
    (17 ∣ chord 2 b i j 7 ↔ b (8*i+7)%17 = 9) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hh := unit17 h hm
  have he := val_turn (by decide) h hij 17
  rw [hh 0 (by decide),hh 1 (by decide),hh 2 (by decide),hh 3 (by decide),
    hh 4 (by decide),hh 5 (by decide),hh 6 (by decide)] at he
  constructor
  · rw [show padicValNat 17 (cycle 2 0) = 0 by decide +kernel,
      show padicValNat 17 (cycle 2 1) = 0 by decide +kernel,
      show padicValNat 17 (cycle 2 2) = 0 by decide +kernel,
      show padicValNat 17 (cycle 2 3) = 0 by decide +kernel,
      show padicValNat 17 (cycle 2 4) = 0 by decide +kernel,
      show padicValNat 17 (cycle 2 5) = 0 by decide +kernel,
      show padicValNat 17 (cycle 2 6) = 1 by decide +kernel,
      show padicValNat 17 (cycle 2 7) = 0 by decide +kernel] at he
    simp only [add_zero] at he
    exact he.symm
  have ht := hm 7 (by decide)
  change b (8*i+7)%17 = b (8*j+7)%17 at ht
  change 17 ∣ b (8*i+7)+b (8*j+7)+16 ↔ _
  omega

end OddGreedy.PowerTest.Returns


/- # Binary expansion and the variable binary factors in cycle 1 -/

namespace OddGreedy.PowerTest.Returns
open Box42 Sieve OddGreedy.PowerTest.Dyadic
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
  have hn := (chord_pos (by decide : 2 < 5) b i j k).ne'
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
  have hn := (chord_pos (by decide : 1 < 5) b i j k).ne'
  have hl := one_le_padicValNat_of_dvd hn hs.1
  have ht : ¬2 ≤ padicValNat 2 (chord 1 b i j k) := fun he =>
    hs.2 ((padicValNat_dvd_iff_le hn).mpr he)
  omega

lemma deep_binary (h : Chain (cycle 1) b) (hm : matchBlock 4 b i j) {k : ℕ} (hk : k < 8)
    (hc : cycle 1 (k+1) = 34) : 2 ≤ padicValNat 2 (chord 1 b i j k) := by
  have hu := hm k hk
  unfold Nat.ModEq at hu
  have ho := Nat.odd_iff.mp (h.adm (8*i+k)).2.1
  apply (padicValNat_dvd_iff_le (chord_pos (by decide : 1 < 5) b i j k).ne').mp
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


/-
# Eventual isometries at 2 on cycle 1 and 23 on cycle 2

A small number of residue transitions suffice to locate each pair of
returns in a region with constant chord valuations.
-/

namespace OddGreedy.PowerTest.Returns
open Box42 OddGreedy.PowerTest.Dyadic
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
      (chord_pos (by decide : 2 < 5) b i j 1).ne').mpr hv)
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
    have hd := (padicValNat_dvd_iff_le (chord_pos (by decide : 1 < 5) b i j k).ne').mpr ht
    rw [chord,hc] at hd
    exact hf (((((ha k hk).add (hb k hk)).add_right 34).dvd_iff dvd_rfl).mp hd)
  have := hu 4 (by decide) (by decide) (by decide)
  have := hu 6 (by decide) (by decide) (by decide)
  omega

end OddGreedy.PowerTest.Returns


/- # The expanding and neutral branches at 17 on cycle 2 -/

namespace OddGreedy.PowerTest.Returns
open Box42 OddGreedy.PowerTest.Dyadic
set_option maxHeartbeats 2000000
variable {b : ℕ → ℕ} {s i j : ℕ}

def critical17 (b : ℕ → ℕ) (i : ℕ) := b (8*i+7)%17 = 9
def digit17 (b : ℕ → ℕ) (i : ℕ) := b (8*i+7)%289 / 17
def next17 (x : ℕ) := (2*x*x + 4*x + 13)%17
def fixed17 (k : ℕ) := [6,3,10,9,5,8,5,9][k]!
def start17 (x : ℕ) := ((9+17*x)*(25+17*x)*inverse 17 29 1)%4913
def six17 (x : ℕ) := next17 (next17 (next17 (next17 (next17 (next17 x)))))

lemma digit17_bound (b : ℕ → ℕ) (i : ℕ) : digit17 b i < 17 := by unfold digit17; omega

lemma split17 (hc : critical17 b i) : b (8*i+7) ≡ 9+17*digit17 b i [MOD 289] := by
  unfold critical17 at hc
  unfold Nat.ModEq digit17
  omega

set_option maxHeartbeats 0 in
lemma check17 : ∀ x : Fin 17,
    4913 ∣ 289 * Nat.gcd 289 (2*(9+17*x.val)+cycle 2 8) ∧
    (9+17*x.val)*(9+17*x.val+cycle 2 8) ≡ cycle 2 7 * start17 x [MOD 4913] ∧
    Reads (roll 2 17 4913 (start17 x) 7) 289 (9+17*next17 x) ∧
    ∀ k : Fin 8, Reads (roll 2 17 4913 (start17 x) k) 17 (fixed17 k) := by decide +kernel

lemma step17 (h : Chain (cycle 2) b) (hc : critical17 b i) :
    critical17 b (i+1) ∧ digit17 b (i+1) = next17 (digit17 b i) ∧
    ∀ k < 8, b (8*(i+1)+k) ≡ fixed17 k [MOD 17] := by
  obtain ⟨ha,hb,hd,he⟩ := check17 ⟨_,digit17_bound b i⟩
  have hw : point b (i+1) ≡ start17 (digit17 b i) [MOD 4913] := by
    rw [point,Nat.mul_succ]
    exact advance h (split17 hc) _ _ 4913 (by decide) ha hb (by decide)
  have hz : b (8*(i+1)+7) ≡ 9+17*next17 (digit17 b i) [MOD 289] := read_ok h hw hd
  refine ⟨?_,?_,fun k hk => read_ok h hw (he ⟨k,hk⟩)⟩
  · unfold Nat.ModEq at hz
    unfold critical17
    omega
  unfold Nat.ModEq next17 digit17 at *
  omega

lemma persistent17 (h : Chain (cycle 2) b) (hc : critical17 b s) (hi : s ≤ i) :
    critical17 b i := by
  induction i,hi using Nat.le_induction with
  | base => exact hc
  | succ i _ ih => exact (step17 h ih).1

lemma six_steps (h : Chain (cycle 2) b) (hc : critical17 b i) :
    digit17 b (i+6) = six17 (digit17 b i) := by
  have hv (k : ℕ) := (step17 h (persistent17 h hc (Nat.le_add_right i k))).2.1
  rw [hv 5,hv 4,hv 3,hv 2,hv 1,hv 0]
  rfl

lemma matching17 (h : Chain (cycle 2) b) (hc : critical17 b s)
    (hi : s < i) (hj : s < j) : matchBlock 17 b i j := by
  have hv (l : ℕ) (hl : s < l) (k : ℕ) (hk : k < 8) : b (8*l+k) ≡ fixed17 k [MOD 17] := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    exact (step17 h (persistent17 h hc (show s ≤ u by omega))).2.2 k hk
  exact fun k hk => (hv _ hi k hk).trans (hv _ hj k hk).symm

lemma exclude17 (h : Chain (cycle 2) b) (hc : critical17 b s)
    (hi : s+6 ≤ i) (hj : s+6 ≤ j) : ¬289 ∣ chord 2 b i j 7 := by
  have hv : ∀ x y : Fin 17, ¬289 ∣ (9+17*six17 x)+(9+17*six17 y)+16 := by decide +kernel
  have he (l : ℕ) (hl : s+6 ≤ l) :
      b (8*l+7) ≡ 9+17*six17 (digit17 b (l-6)) [MOD 289] := by
    rw [← six_steps h (persistent17 h hc (show s ≤ l-6 by omega)),Nat.sub_add_cancel (by omega)]
    exact split17 (persistent17 h hc (by omega))
  exact fun hd => hv ⟨_,digit17_bound b (i-6)⟩ ⟨_,digit17_bound b (j-6)⟩
    (((((he i hi).add (he j hj)).add_right 16).dvd_iff dvd_rfl).mp hd)

theorem isometry17 (h : Chain (cycle 2) b) (hc : critical17 b s)
    (hi : s+6 ≤ i) (hij : i < j) :
    matchBlock 17 b i j ∧ level 17 b (i+1) (j+1) = level 17 b i j := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hm := matching17 h hc (by omega : s < i) (by omega : s < j)
  obtain ⟨he,hv⟩ := gain17 h hij hm
  have hd := hv.mpr (persistent17 h hc (by omega))
  have hl := one_le_padicValNat_of_dvd (chord_pos (by decide : 2 < 5) b i j 7).ne' hd
  have hu : ¬2 ≤ padicValNat 17 (chord 2 b i j 7) := fun ha =>
    exclude17 h hc hi (by omega) ((padicValNat_dvd_iff_le
      (chord_pos (by decide : 2 < 5) b i j 7).ne').mpr ha)
  exact ⟨hm,by omega⟩

/-- No assumption about which branch the actual witness follows. -/
theorem test_dichotomy17 {t : ℝ} (ht : Test (cycle 2) t) :
    let b := witness (cycle 2) t
    ((∀ i, ¬critical17 b i) ∧ ∀ i j, i < j → matchBlock 17 b i j →
      level 17 b (i+1) (j+1) + 1 = level 17 b i j) ∨
    (∃ s, critical17 b s ∧ ∀ i j, s+6 ≤ i → i < j →
      matchBlock 17 b i j ∧ level 17 b (i+1) (j+1) = level 17 b i j) := by
  let b := witness (cycle 2) t
  have h : Chain (cycle 2) b := (test_data (properties 2 (by decide)).1 ht).chain
  by_cases hc : ∃ s, critical17 b s
  · obtain ⟨s,hs⟩ := hc
    exact .inr ⟨s,hs,fun _ _ hi hij => isometry17 h hs hi hij⟩
  push Not at hc
  refine .inl ⟨hc,fun i j hij hm => ?_⟩
  obtain ⟨he,hv⟩ := gain17 h hij hm
  rw [padicValNat.eq_zero_of_not_dvd (fun hd => hc i (hv.mp hd)),add_zero] at he
  exact he

end OddGreedy.PowerTest.Returns

