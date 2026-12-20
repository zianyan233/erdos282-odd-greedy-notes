import Mathlib

/-!
The critical values of successive odd-greedy denominator maps do not collide.
Use the doubled coordinate X = 2b, so that the critical point is -r.
This file proves a statement on the rational images of those points.
-/

namespace OddCriticalValues

def step (D r : ℕ) (x : ℚ) : ℚ :=
  x * (x + ↑(2*r)) / ↑(2*D)

theorem doubled (D r : ℕ) (x : ℚ) :
    step D r (2*x) = 2 * (x * (x + r) / D) := by
  unfold step
  push_cast
  rw [div_mul_eq_div_div]
  ring

/-- The starting value at time i is the finite critical point of step i. -/
def critical (D r : ℕ → ℕ) (i : ℕ) : ℕ → ℚ
  | 0 => -(r i : ℚ)
  | t+1 => if i ≤ t then step (D t) (r t) (critical D r i t) else -(r i : ℚ)

theorem start (D r : ℕ → ℕ) (i : ℕ) :
    critical D r i i = -(r i : ℚ) := by
  cases i with
  | zero => rfl
  | succ t => simp [critical]

variable {p : ℕ} [Fact p.Prime] {D r : ℕ → ℕ}

private theorem pos {d : ℕ} (hd : 0 < d) : 0 < padicNorm p (↑(2*d)) :=
  lt_of_le_of_ne (padicNorm.nonneg _)
    (Ne.symm (padicNorm.nonzero (by exact_mod_cast (show (2*d : ℕ) ≠ 0 by positivity))))

private theorem norm_step {d r : ℕ} {x : ℚ} (hx : 1 < padicNorm p x) :
    padicNorm p (step d r x) =
      padicNorm p x * padicNorm p x / padicNorm p (↑(2*d)) := by
  have hr := lt_of_le_of_lt (padicNorm.of_nat (p := p) (2*r)) hx
  rw [step, padicNorm.div, padicNorm.mul, padicNorm.add_eq_max_of_ne hr.ne',
    max_eq_left hr.le]

private theorem grows {d r : ℕ} (hd : 0 < d) {x : ℚ} (hx : 1 < padicNorm p x) :
    1 < padicNorm p (step d r x) := by
  rw [norm_step hx, lt_div_iff₀ (pos hd), one_mul]
  exact lt_of_le_of_lt (padicNorm.of_nat _) (one_lt_mul_of_lt_of_le hx hx.le)

private theorem order_step {d r : ℕ} (hd : 0 < d) {x y : ℚ} (hx : 1 < padicNorm p x)
    (hy : padicNorm p y < padicNorm p x) :
    padicNorm p (step d r y) < padicNorm p (step d r x) := by
  rw [norm_step hx, step, padicNorm.div, padicNorm.mul]
  apply div_lt_div_of_pos_right _ (pos hd)
  have hsum : padicNorm p (y + ↑(2*r)) < padicNorm p x :=
    lt_of_le_of_lt padicNorm.nonarchimedean
      (max_lt hy (lt_of_le_of_lt (padicNorm.of_nat _) hx))
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hy.le hsum (padicNorm.nonneg _)
    (lt_trans zero_lt_one hx)

private theorem escape (hd : ∀ i, 0 < D i) {i : ℕ} (hdi : p ∣ D i) (hri : ¬ p ∣ r i)
    (t : ℕ) (hit : i < t) : 1 < padicNorm p (critical D r i t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [critical, if_pos (by omega : i ≤ t)]
    by_cases h : i = t
    · subst t
      rw [start, step, padicNorm.div, padicNorm.mul,
        show -(r i : ℚ) + ↑(2 * r i) = (r i : ℚ) by push_cast; ring,
        padicNorm.neg, (padicNorm.nat_eq_one_iff _).mpr hri, one_mul,
        lt_div_iff₀ (pos (hd i)), one_mul]
      exact (padicNorm.nat_lt_one_iff _).mpr (hdi.trans (dvd_mul_left _ _))
    · exact grows (hd t) (ih (by omega))

private theorem separated (hd : ∀ i, 0 < D i) {i j : ℕ}
    (hdi : p ∣ D i) (hri : ¬ p ∣ r i) (hij : i < j) (t : ℕ) (hjt : j ≤ t) :
    padicNorm p (critical D r j t) < padicNorm p (critical D r i t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : j = t+1
    · subst j
      rw [start, padicNorm.neg]
      exact lt_of_le_of_lt (padicNorm.of_nat _) (escape hd hdi hri _ hij)
    · rw [critical, if_pos (by omega : j ≤ t), critical, if_pos (by omega : i ≤ t)]
      exact order_step (hd t) (escape hd hdi hri _ (by omega)) (ih (by omega))

/-- For D i = a i * g i, with a i > 1 coprime to r i, earlier critical points
have images distinct from all later critical points and all their later images. -/
theorem no_collision (a : ℕ → ℕ) (ha : ∀ i, 1 < a i) (hd : ∀ i, 0 < D i)
    (hdiv : ∀ i, a i ∣ D i) (hcop : ∀ i, (a i).Coprime (r i))
    {i j t : ℕ} (hij : i < j) (hjt : j ≤ t) : critical D r i t ≠ critical D r j t := by
  obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd (ha i).ne'
  let : Fact q.Prime := ⟨hq⟩
  have hqr : ¬q ∣ r i := fun h =>
    Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqa, h⟩ (hcop i)
  intro he
  exact (separated hd (hqa.trans (hdiv i)) hqr hij t hjt).ne' (congrArg (padicNorm q) he)

#print axioms no_collision
#print axioms doubled

end OddCriticalValues
