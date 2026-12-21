import Isometry

/-! # The expanding and neutral branches at 17 on cycle 2 -/

namespace OddGreedy.PowerTest.Returns
open Wide OddGreedy.PowerTest.Dyadic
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
  have hl := one_le_padicValNat_of_dvd (chord_pos (by decide : 2 < 3) b i j 7).ne' hd
  have hu : ¬2 ≤ padicValNat 17 (chord 2 b i j 7) := fun ha =>
    exclude17 h hc hi (by omega) ((padicValNat_dvd_iff_le
      (chord_pos (by decide : 2 < 3) b i j 7).ne').mpr ha)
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
