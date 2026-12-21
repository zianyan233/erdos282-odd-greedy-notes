import DoublePole

/-!
# A finite carry filtration for the polynomial jets

In even degree 2m the order at row i is m(2t-a)+ai. Test the powers
with those orders as exponents. A centered second difference of their
second numerators removes both the intercept and the entire H term.
This is a local calculation on rational jets. It uses no height theorem
for algebraic marks.
-/
namespace OddGreedy.PowerTest.Jets
open Polynomial Box42 Returns
noncomputable section
set_option maxHeartbeats 2200000

def carry (U V u : ℝ) : ℕ := (⌊(U+V)*u⌋ - ⌊U*u⌋ - ⌊V*u⌋).toNat

lemma binary_carry (U V u : ℝ) : carry U V u = 0 ∨ carry U V u = 1 := by
  unfold carry
  rw [add_mul]
  have h := Int.le_floor_add (U*u) (V*u)
  have h' := Int.le_floor_add_floor (U*u) (V*u)
  omega

lemma first_carry {U u : ℝ} (hl : 1/2 ≤ U*u) (hu : U*u < 1) : carry U U u = 1 := by
  have ha : ⌊U*u⌋ = 0 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have hb : ⌊(U+U)*u⌋ = 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> nlinarith)
  simp [carry,ha,hb]

def row (m t a i : ℕ) := m*(2*t-a)+a*i

lemma center_rows {m t a i : ℕ} (ha : a ≤ 2*t) (hi : i ≤ 2*m) :
    row m t a i + row m t a (2*m-i) = 2*(2*m*t) := by
  unfold row
  linear_combination (norm := ring) 2*m*Nat.sub_add_cancel ha + a*Nat.sub_add_cancel hi

def curvature (D H v k : ℕ) := (k+2) * ((k+1)*D^2 + 2*v*H)

lemma curvature_difference (D H v k a : ℕ) :
    curvature D H v k + curvature D H v (k+2*a) =
      2*curvature D H v (k+a) + 2*a^2*D^2 := by
  unfold curvature
  ring

lemma curvature_unit {p D a : ℕ} (hp : p.Prime) (h₂ : ¬p ∣ 2) (hD : ¬p ∣ D)
    (ha : ¬p ∣ a) (H v k : ℕ) :
    ∃ i ≤ 2, ¬p ∣ curvature D H v (k+a*i) := by
  by_contra! h
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂' := h 2 le_rfl
  rw [mul_zero,add_zero] at h₀
  rw [mul_one] at h₁
  rw [mul_comm a 2] at h₂'
  have hu := dvd_add h₀ h₂'
  rw [curvature_difference] at hu
  have hd := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h₁ 2)).mpr hu
  exact hp.coprime_iff_not_dvd.mp (((hp.coprime_iff_not_dvd.mpr h₂).mul_right
    ((hp.coprime_iff_not_dvd.mpr ha).pow_right 2)).mul_right
    ((hp.coprime_iff_not_dvd.mpr hD).pow_right 2)) hd

def rowFirst (r n z q : ℕ) := (derivative (B r n ^ q)).eval (z:ℚ)
def rowSecond (r n z q : ℕ) := (derivative (derivative (B r n ^ q))).eval (z:ℚ) / 2

variable {r : ℕ} {b : ℕ → ℕ}

lemma row_formula (hr : r < 5) (h : Path (cycle r) b) (n k : ℕ) :
    rowFirst r n (b 0) (k+2) =
      (↑((k+2) * b n ^ (k+1) * firstNum r b n) : ℚ) / ↑(leading r n) ∧
    rowSecond r n (b 0) (k+2) =
      (↑(b n ^ k * curvature (firstNum r b n) (secondNum r b n) (b n) k) : ℚ) /
        ↑(2*leading r n^2 : ℕ) := by
  have he := orbit hr rfl h.law
  obtain ⟨h₁,h₂⟩ := fractions hr he n
  have hp : (leading r n:ℚ) ≠ 0 := by exact_mod_cast (leading_pos hr _).ne'
  have hv : (derivative (derivative (B r n))).eval (b 0:ℚ) =
      2 * ((secondNum r b n:ℚ) / (leading r n:ℚ)^2) := by
    rw [← h₂,second]
    ring
  have ht := he n
  unfold value at ht
  unfold tangent at h₁
  unfold rowFirst rowSecond curvature
  simp only [derivative_pow_succ,derivative_mul,derivative_C,zero_mul,zero_add,
    eval_mul,eval_add,eval_pow,eval_C,hv,h₁,ht]
  push_cast
  constructor <;> field_simp <;> ring

def FullRow (r n z q : ℕ) :=
  padicValNat (prime r) (rowFirst r n z q).den = padicValNat (prime r) (leading r n) ∧
  padicValNat (prime r) (rowSecond r n z q).den = 2 * padicValNat (prime r) (leading r n)

lemma prime_large (hr : r < 5) : 2 < prime r := by interval_cases r <;> decide +kernel

theorem three_rows (hr : r < 5) (h : Path (cycle r) b) (n k a : ℕ) (ha : ¬prime r ∣ a) :
    ∃ i ≤ 2, FullRow r n (b 0) (k+a*i+2) := by
  obtain ⟨hp,_,hd,_⟩ := certificate hr
  let : Fact (prime r).Prime := ⟨hp⟩
  have ht : ¬prime r ∣ 2 := fun hh => (prime_large hr).not_ge (Nat.le_of_dvd (by decide) hh)
  have hu := (pathUnit hr h n).symm.of_dvd_left hd
  obtain ⟨i,hi,hc⟩ := curvature_unit hp ht (unit_first hr h n) ha (secondNum r b n) (b n) k
  have hh := hp.coprime_iff_not_dvd.mpr hc
  have hj := (Nat.coprime_mul_iff_right.mp hh).1
  have hm := hp.coprime_iff_not_dvd.mp ((hj.mul_right (hu.pow_right (k+a*i+1))).mul_right
    (hp.coprime_iff_not_dvd.mpr (unit_first hr h n)))
  have hs := hp.coprime_iff_not_dvd.mp ((hu.pow_right (k+a*i)).mul_right hh)
  refine ⟨i,hi,?_⟩
  unfold FullRow
  have hl := leading_pos hr n
  rw [(row_formula hr h n (k+a*i)).1,(row_formula hr h n (k+a*i)).2,val_den hl hm,
    val_den (by positivity) hs,padicValNat.mul (by decide) (by positivity),
    padicValNat.pow,padicValNat.eq_zero_of_not_dvd ht,zero_add]
  exact ⟨rfl,rfl⟩

/-- Every three consecutive filtered orders of at least two contain a row
with both full poles. The same assertion holds after summing carry profiles
by using the sum as t in the affine progression. -/
theorem filtered_rows (hr : r < 5) (h : Path (cycle r) b)
    (n m t a i : ℕ) (ha : ¬prime r ∣ a) (hi : i+2 ≤ 2*m)
    (hl : 2 ≤ row m t a i) :
    ∃ l, i ≤ l ∧ l ≤ i+2 ∧ l ≤ 2*m ∧ FullRow r n (b 0) (row m t a l) := by
  obtain ⟨k,hk,hf⟩ := three_rows hr h n (row m t a i-2) a ha
  refine ⟨i+k,by omega,by omega,by omega,?_⟩
  rwa [show row m t a (i+k) = row m t a i-2+a*k+2 by
    unfold row at *; rw [mul_add a]; omega]

theorem test_carry_rows (hr : r < 5) {t : ℝ} (ht : Test (cycle r) t)
    (j m i a : ℕ) (U V u : ℝ) (ha : 0 < a) (hc : a ≤ 2*carry U V u)
    (hi : i+2 ≤ 2*m) (hl : 2 ≤ row m (carry U V u) a i) :
    ∃ l, i ≤ l ∧ l ≤ i+2 ∧ l ≤ 2*m ∧
      FullRow r (8*(j+1)) (witness (cycle r) t 0) (row m (carry U V u) a l) := by
  have hw := (properties r hr).1
  apply filtered_rows hr ((test_data hw ht).chain.path hw) _ _ _ _ _ _ hi hl
  intro hd
  have := Nat.le_of_dvd ha hd
  have := binary_carry U V u
  have := prime_large hr
  omega

end
end OddGreedy.PowerTest.Jets
