import ExpansionLaw

/-!
# Exact laws at the remaining primes

In cycle 2 the 23-critical step is at phase 1. It supplies a digit
before division at phase 5 and forces the phase-6 input. The 17-critical
step at phase 7 has a different location relative to the division.
-/

namespace OddGreedy.PowerTest.Returns
open Wide Sieve OddGreedy.PowerTest.Dyadic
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

lemma gap_pos (hr : r < 3) (h : Chain (cycle r) b) (hij : i < j) (k : ℕ) :
    0 < gap b i j k := Nat.sub_pos_of_lt (strict hr h (by omega))

lemma chord_pos (hr : r < 3) (b : ℕ → ℕ) (i j k : ℕ) : 0 < chord r b i j k :=
  Nat.add_pos_right _ ((properties r hr).1.pos _)

lemma valuation (hr : r < 3) (h : Chain (cycle r) b) (hij : i < j)
    (p : ℕ) [Fact p.Prime] (k : ℕ) :
    padicValNat p (gap b i j k) + padicValNat p (chord r b i j k) =
    padicValNat p (gap b i j (k+1)) + padicValNat p (cycle r k) := by
  have he := congrArg (padicValNat p) (secant_eq hr h hij k)
  rw [padicValNat.mul ((properties r hr).1.pos _).ne' (gap_pos hr h hij _).ne',
    padicValNat.mul (chord_pos hr b i j k).ne' (gap_pos hr h hij _).ne'] at he
  omega

def level (p : ℕ) (b : ℕ → ℕ) (i j : ℕ) := padicValNat p (point b j - point b i)

lemma val_turn (hr : r < 3) (h : Chain (cycle r) b) (hij : i < j)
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
  · apply one_le_padicValNat_of_dvd (chord_pos (by decide : 2 < 3) b i j 1).ne'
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
