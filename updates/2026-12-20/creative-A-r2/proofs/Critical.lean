import Mathlib

/-!
A critical orbit test for the denominator quadratics in odd greedy.
Everything here is over the rationals. No periodicity is assumed.
-/
namespace OddCapture

variable (p : ℕ) [hp : Fact p.Prime]

/-- A locally legal value is integral and is a unit when p divides the numerator. -/
def Legal (a : ℕ) (y : ℚ) : Prop :=
  padicNorm p y ≤ 1 ∧ (p ∣ a → padicNorm p y = 1)

def quad (D r : ℕ) (z : ℚ) := z * (z + r) / D

/-- Start the rational orbit at the critical point of step i. -/
def crit (D r : ℕ → ℕ) (i : ℕ) : ℕ → ℚ
  | 0 => -(r i : ℚ) / 2
  | j+1 => quad (D (i+j)) (r (i+j)) (crit D r i j)

/-- The odd greedy specialization has r i = g i * a (i+1) and D i = a i * g i. -/
structure Run (a D r b : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < D i
  div : ∀ i, a i ∣ D i
  reg : ∀ i, 0 < 2 * b i + r i
  unit : ∀ i, p ∣ a i → ¬p ∣ b i
  step : ∀ i, (b (i+1) : ℚ) = quad (D i) (r i) (b i)

def e (D : ℕ → ℕ) (i : ℕ) : ℤ := padicValRat p (D i)
def w (r b : ℕ → ℕ) (i : ℕ) : ℤ := padicValRat p (2 * (b i : ℚ) + r i)
def drift (D r b : ℕ → ℕ) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range i, (e p D j - w p r b j)
def score (D r b : ℕ → ℕ) (i : ℕ) : ℤ := drift p D r b i + w p r b i

variable {p} {a D r b : ℕ → ℕ}

private theorem one_lt : 1 < (p : ℚ) := by exact_mod_cast hp.out.one_lt

omit hp in
private theorem derivative (h : Run p a D r b) (i : ℕ) :
    padicNorm p (2 * (b i : ℚ) + r i) = (p : ℚ) ^ (-w p r b i) := by
  have hne : 0 < 2 * (b i : ℚ) + r i := by exact_mod_cast h.reg i
  exact padicNorm.eq_zpow_of_nonzero hne.ne'

omit hp in
private theorem denNorm (h : Run p a D r b) (i : ℕ) :
    padicNorm p (D i) = (p : ℚ) ^ (-e p D i) :=
  padicNorm.eq_zpow_of_nonzero (by exact_mod_cast (h.pos i).ne')

private theorem w_nonneg (h : Run p a D r b) (i : ℕ) : 0 ≤ w p r b i := by
  have hu : padicNorm p (2 * (b i : ℚ) + r i) ≤ 1 := by
    simpa using padicNorm.of_nat (p := p) (2 * b i + r i)
  rw [derivative h i, ← zpow_zero (p : ℚ), zpow_le_zpow_iff_right₀ one_lt] at hu
  omega

private theorem e_pos (h : Run p a D r b) (i : ℕ) (hd : p ∣ a i) : 0 < e p D i := by
  have hu := (padicNorm.nat_lt_one_iff (p := p) (D i)).mpr (hd.trans (h.div i))
  rw [denNorm h i, ← zpow_zero (p : ℚ), zpow_lt_zpow_iff_right₀ one_lt] at hu
  omega

private theorem drift_step (p : ℕ) (D r b : ℕ → ℕ) (j : ℕ) :
    drift p D r b (j+1) = drift p D r b j + (e p D j - w p r b j) := by
  simp only [drift, Finset.sum_range_succ]

private theorem secant (h : Run p a D r b) (k : ℕ) (z : ℚ) :
    padicNorm p (quad (D k) (r k) z - b (k+1)) =
      padicNorm p (z - b k) *
        padicNorm p ((2 * (b k : ℚ) + r k) + (z - b k)) / padicNorm p (D k) := by
  rw [h.step k, ← padicNorm.mul, ← padicNorm.div]
  congr 1
  unfold quad
  ring

private theorem start (h : Run p a D r b) (odd : p ≠ 2) (i : ℕ) :
    padicNorm p (crit D r i 0 - b i) = (p : ℚ) ^ (-w p r b i) := by
  have hn : padicNorm p 2 = 1 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simpa using padicNorm.padicNorm_of_prime_of_ne odd
  rw [show crit D r i 0 - (b i : ℚ) = -(2 * (b i : ℚ) + r i) / 2 by
        rw [crit]; ring, padicNorm.div, padicNorm.neg, hn, div_one, derivative h]

private theorem shadow (h : Run p a D r b) (odd : p ≠ 2) (i j : ℕ)
    (bound : ∀ l < j, score p D r b (i+l) ≤ score p D r b i) :
    padicNorm p (crit D r i j - b (i+j)) ≤ (p : ℚ) ^ (drift p D r b (i+j) - score p D r b i) := by
  induction j with
  | zero => simp [start h odd, score]
  | succ j ih =>
    have he := bound j (by omega)
    unfold score at he
    have ih' := ih (fun l hl => bound l (by omega))
    have ha : padicNorm p (crit D r i j - b (i+j)) ≤ (p : ℚ) ^ (-w p r b (i+j)) :=
      ih'.trans ((zpow_le_zpow_iff_right₀ one_lt).mpr (by unfold score; omega))
    rw [crit, ← Nat.add_assoc, secant h, denNorm h, drift_step]
    have hb := le_trans (padicNorm.nonarchimedean (p := p)
      (q := 2 * (b (i+j) : ℚ) + r (i+j)) (r := crit D r i j - b (i+j)))
      (max_le (derivative h _).le ha)
    refine (div_le_div_of_nonneg_right
      (mul_le_mul ih' hb (padicNorm.nonneg _) (by positivity)) (by positivity)).trans ?_
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    rw [← zpow_add₀ hp0, ← zpow_sub₀ hp0]
    exact (zpow_le_zpow_iff_right₀ one_lt).mpr (by omega)

private theorem legal_of_close (h : Run p a D r b) (j : ℕ) (y : ℚ)
    (hc : padicNorm p (y - b j) ≤ 1)
    (hs : p ∣ a j → padicNorm p (y - b j) < 1) : Legal p (a j) y := by
  have hu : padicNorm p y ≤ 1 := by
    simpa using le_trans (padicNorm.nonarchimedean (p := p)
      (q := y - b j) (r := b j)) (max_le hc (padicNorm.of_nat _))
  refine ⟨hu, fun hd => ?_⟩
  have hb := (padicNorm.nat_eq_one_iff (p := p) _).mpr (h.unit j hd)
  have hn : padicNorm p (y - b j) ≠ padicNorm p (b j) := by
    rw [hb]
    exact (hs hd).ne
  simpa [hb, max_eq_right (hs hd).le] using padicNorm.add_eq_max_of_ne hn

/-- A finite certificate. A score that is maximal looking forward through j+1
gives a legal local critical orbit through the j-th successor. -/
theorem capture (h : Run p a D r b) (odd : p ≠ 2) (i j : ℕ)
    (bound : ∀ l ≤ j+1, score p D r b (i+l) ≤ score p D r b i) :
    Legal p (a (i+j)) (crit D r i j) := by
  have hz := shadow h odd i j (fun l hl => bound l (by omega))
  have h1 := bound j (by omega)
  have h2 := bound (j+1) le_rfl
  rw [← Nat.add_assoc] at h2
  unfold score at h1 h2
  rw [drift_step] at h2
  have hw := w_nonneg h (i+j)
  have hw' := w_nonneg h (i+j+1)
  apply legal_of_close h (i+j)
  · apply hz.trans
    rw [← zpow_zero (p : ℚ), zpow_le_zpow_iff_right₀ one_lt]
    unfold score
    omega
  · intro hd
    have he := e_pos h (i+j) hd
    apply lt_of_le_of_lt hz
    rw [← zpow_zero (p : ℚ), zpow_lt_zpow_iff_right₀ one_lt]
    unfold score
    omega

/-- A bounded score forces an infinite local critical orbit starting at
some phase. The origin may depend on the prime. -/
theorem capture_infinite (h : Run p a D r b) (odd : p ≠ 2)
    (upper : ∃ B : ℤ, ∀ i, score p D r b i ≤ B) :
    ∃ i, ∀ j, Legal p (a (i+j)) (crit D r i j) := by
  classical
  obtain ⟨B, hB⟩ := upper
  let gap (i : ℕ) := (B - score p D r b i).toNat
  have ex : ∃ n, ∃ i, gap i = n := ⟨gap 0, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec ex
  refine ⟨i, fun j => capture h odd i j (fun l _ => ?_)⟩
  have hr := Nat.find_min' ex (show ∃ k, gap k = gap (i+l) from ⟨_,rfl⟩)
  rw [← hi] at hr
  unfold gap at hr
  have := hB i
  have := hB (i+l)
  omega

/-- A uniform exit time for all critical points forces record gains at
an adaptive horizon independent of the starting phase. -/
theorem gain (h : Run p a D r b) (odd : p ≠ 2) (H : ℕ)
    (exits : ∀ i, ∃ j ≤ H, ¬Legal p (a (i+j)) (crit D r i j)) (i : ℕ) :
    ∃ k, i < k ∧ k ≤ i + H + 1 ∧ score p D r b i < score p D r b k := by
  obtain ⟨j, hj, hj'⟩ := exits i
  by_contra! hn
  apply hj' (capture h odd i j _)
  intro l hl
  by_cases hz : l = 0
  · simp [hz]
  exact hn _ (by omega) (by omega)

omit hp in
private theorem record_at (M : ℕ → ℤ) (H : ℕ)
    (inc : ∀ i, ∃ k, i < k ∧ k ≤ i + H + 1 ∧ M i < M k) (n : ℕ) :
    ∃ j, n ≤ j ∧ j ≤ n+H ∧ (j : ℤ) ≤ (H+1 : ℤ) * (M j - M 0) := by
  induction n with
  | zero => exact ⟨0, by omega, by omega, by simp⟩
  | succ n ih =>
    obtain ⟨j, hn, hj, hr⟩ := ih
    by_cases hjn : j = n
    · subst j
      obtain ⟨k, hk, hk', hM⟩ := inc n
      have hg := mul_le_mul_of_nonneg_left (show M n + 1 ≤ M k by omega)
        (show 0 ≤ (H+1 : ℤ) by omega)
      refine ⟨k, by omega, by omega, ?_⟩
      have hk'' : (k : ℤ) ≤ n + (H : ℤ) + 1 := by omega
      linarith
    · exact ⟨j, by omega, by omega, hr⟩


private theorem close_bound (h : Run p a D r b) (odd : p ≠ 2) (E : ℤ)
    (he : ∀ i, e p D i ≤ E) (hE : 0 ≤ E) (i j : ℕ) (big : j * E < w p r b i) :
    padicNorm p (crit D r i j - b (i+j)) ≤ (p : ℚ) ^ ((j:ℤ) * E - w p r b i) := by
  induction j with
  | zero => simp [start h odd]
  | succ j ih =>
    rw [Nat.cast_succ] at big
    have small : (j : ℤ) * E < w p r b i := by linarith
    have hi := ih small
    have ha : padicNorm p (crit D r i j - b (i+j)) ≤ 1 := by
      apply hi.trans
      rw [← zpow_zero (p : ℚ), zpow_le_zpow_iff_right₀ one_lt]
      omega
    rw [crit, ← Nat.add_assoc, secant h, denNorm h, Nat.cast_succ]
    have hc : padicNorm p (2 * (b (i+j) : ℚ) + r (i+j)) ≤ 1 := by
      simpa using padicNorm.of_nat (p := p) (2 * b (i+j) + r (i+j))
    have hb := le_trans (padicNorm.nonarchimedean (p := p)
      (q := 2 * (b (i+j) : ℚ) + r (i+j)) (r := crit D r i j - b (i+j))) (max_le hc ha)
    refine (div_le_div_of_nonneg_right
      (mul_le_mul hi hb (padicNorm.nonneg _) (by positivity)) (by positivity)).trans ?_
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    rw [mul_one, ← zpow_sub₀ hp0, zpow_le_zpow_iff_right₀ one_lt]
    linarith [he (i+j)]

theorem bounded_w (h : Run p a D r b) (odd : p ≠ 2) (H : ℕ) (E : ℤ)
    (he : ∀ i, e p D i ≤ E) (hE : 0 ≤ E)
    (exits : ∀ i, ∃ j ≤ H, ¬Legal p (a (i+j)) (crit D r i j)) (i : ℕ) :
    w p r b i ≤ H * E := by
  by_contra! hn
  obtain ⟨j,hj,hj'⟩ := exits i
  have ht := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show (j:ℤ) ≤ H by exact_mod_cast hj) hE) hn
  have hs : padicNorm p (crit D r i j - b (i+j)) < 1 := by
    apply lt_of_le_of_lt (close_bound h odd E he hE i j ht)
    rw [← zpow_zero (p : ℚ), zpow_lt_zpow_iff_right₀ one_lt]
    omega
  exact hj' (legal_of_close h (i+j) _ hs.le (fun _ => hs))

/-- The base-p logarithm of the norm of the derivative of the first n maps
grows at least linearly if all critical points fail by a uniform deadline
and the p-parts of the divisors are bounded. -/
theorem expansion (h : Run p a D r b) (odd : p ≠ 2) (H : ℕ) (E : ℤ)
    (he : ∀ i, e p D i ≤ E) (hE : 0 ≤ E)
    (exits : ∀ i, ∃ j ≤ H, ¬Legal p (a (i+j)) (crit D r i j)) (n : ℕ) :
    (n : ℤ) ≤ H + (H+1 : ℤ) * (drift p D r b n + ((H : ℤ)+1) * (H * E)) := by
  let W : ℤ := H * E
  have hw : ∀ i, w p r b i ≤ W := bounded_w h odd H E he hE exits
  have hW := (w_nonneg h 0).trans (hw 0)
  obtain ⟨j, hn, hj, hr⟩ : ∃ j, n ≤ j+H ∧ j ≤ n ∧
      (j : ℤ) ≤ (H+1 : ℤ) * (score p D r b j - score p D r b 0) := by
    by_cases nh : n < H
    · exact ⟨0, by omega, by omega, by simp⟩
    obtain ⟨j, hj, hj', hr⟩ := record_at _ H (gain h odd H exits) (n-H)
    exact ⟨j, by omega, by omega, hr⟩
  have control : ∀ m, j ≤ m → drift p D r b j ≤ drift p D r b m + ((m:ℤ) - j)*W := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have he' : 0 ≤ e p D i := by
        have ha := padicNorm.of_nat (p := p) (D i)
        rw [denNorm h i, ← zpow_zero (p : ℚ), zpow_le_zpow_iff_right₀ one_lt] at ha
        omega
      rw [drift_step, Nat.cast_succ]
      linarith [hw i]
  have ht : score p D r b j - score p D r b 0 ≤ drift p D r b n + (H+1 : ℤ)*W := by
    unfold score
    have h0 : drift p D r b 0 = 0 := by simp [drift]
    have hh := mul_le_mul_of_nonneg_right (show (n:ℤ) - j ≤ H by omega) hW
    linarith [control n hj, hw j, w_nonneg h 0]
  have hs := hr.trans (mul_le_mul_of_nonneg_left ht (show (0 : ℤ) ≤ H+1 by omega))
  change (n : ℤ) ≤ H + (H+1 : ℤ) * (drift p D r b n + ((H : ℤ)+1) * W)
  omega

/-- Two integral paths with the same local observations start at the same
integer. This is a determination theorem, without a periodicity hypothesis. -/
theorem separation (h : Run p a D r b) {c : ℕ → ℕ} (hc : Run p a D r c)
    (odd : p ≠ 2) (H : ℕ) (E : ℤ) (he : ∀ i, e p D i ≤ E) (hE : 0 ≤ E)
    (exits : ∀ i, ∃ j ≤ H, ¬Legal p (a (i+j)) (crit D r i j))
    (same : ∀ i, padicNorm p ((c i : ℚ) - b i) < (p : ℚ) ^ (-(H * E))) :
    c 0 = b 0 := by
  by_contra hn
  let V := padicValRat p ((c 0 : ℚ) - b 0)
  have bound : ∀ n, padicNorm p ((c n : ℚ) - b n) = (p : ℚ) ^ (drift p D r b n - V) := by
    intro n
    induction n with
    | zero =>
      have hn' : (c 0 : ℚ) - b 0 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
      rw [padicNorm.eq_zpow_of_nonzero hn']
      simp [drift, V]
    | succ n ih =>
      have hw := bounded_w h odd H E he hE exits n
      have hs : padicNorm p ((c n : ℚ) - b n) < padicNorm p (2 * (b n : ℚ) + r n) := by
        rw [derivative h n]
        exact (same n).trans_le ((zpow_le_zpow_iff_right₀ one_lt).mpr (by omega))
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      rw [hc.step n, secant h, padicNorm.add_eq_max_of_ne hs.ne', max_eq_left hs.le,
        derivative h n, denNorm h, ih, drift_step, ← zpow_add₀ hp0, ← zpow_sub₀ hp0]
      congr 1
      ring
  let C : ℤ := H + ((H:ℤ)+1) * (V + ((H:ℤ)+1) * (H * E))
  let n : ℕ := C.toNat + 1
  have hmax := le_trans (padicNorm.sub (p := p) (q := c n) (r := b n))
    (max_le (padicNorm.of_nat _) (padicNorm.of_nat _))
  rw [bound, ← zpow_zero (p : ℚ), zpow_le_zpow_iff_right₀ one_lt] at hmax
  have hle : (n : ℤ) ≤ C := (expansion h odd H E he hE exits n).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (show drift p D r b n ≤ V by omega) _) (by omega)) _)
  unfold n at hle
  omega

/-- Interface to the arithmetic equations for a reduced positive trajectory. -/
theorem of_steps (p : ℕ) [hp' : Fact p.Prime] (a b g d : ℕ → ℕ)
    (ha : ∀ i, 0 < a i) (hg : ∀ i, 0 < g i) (co : ∀ i, (a i).Coprime (b i))
    (num : ∀ i, b i + g i * a (i+1) = a i * d i)
    (den : ∀ i, g i * b (i+1) = b i * d i) :
    Run p a (fun i => a i * g i) (fun i => g i * a (i+1)) b := by
  constructor
  · exact fun i => Nat.mul_pos (ha i) (hg i)
  · exact fun i => dvd_mul_right _ _
  · intro i
    exact Nat.add_pos_right _ (Nat.mul_pos (hg i) (ha (i+1)))
  · intro i hi hb
    have h1 := Nat.dvd_gcd hi hb
    rw [(co i).gcd_eq_one] at h1
    exact hp'.out.not_dvd_one h1
  · intro i
    unfold quad
    rw [eq_div_iff (by exact_mod_cast (Nat.mul_pos (ha i) (hg i)).ne')]
    norm_cast
    rw [num i]
    calc
      b (i+1) * (a i * g i) = a i * (g i * b (i+1)) := by ring
      _ = _ := by rw [den i]; ring

#print axioms capture
#print axioms capture_infinite
#print axioms gain
#print axioms bounded_w
#print axioms expansion
#print axioms separation
#print axioms of_steps
end OddCapture
