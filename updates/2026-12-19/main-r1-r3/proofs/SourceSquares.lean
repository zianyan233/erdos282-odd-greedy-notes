import SourceGrowth

/-!
# Square classes of consecutive reduced steps

A short-window version of the square-class result in RAT_CHANGES.md.
The direct square tests need only integer gap estimates.
-/

namespace OddGreedy.Source

/-- These are the two square classes indexed by i+1 in the paper. -/
def K (a b g : ℕ → ℕ) (i : ℕ) := a i * g i * b (i+1)

def H (a d g : ℕ → ℕ) (i : ℕ) := a i * g i * a (i+1) * d (i+1)

def shift (a g : ℕ → ℕ) (i : ℕ) := a i * g i * (g (i+1) * a (i+2))

def PairFree (k h : ℕ) : Prop := ¬IsSquare k ∧ ¬IsSquare h ∧ ¬IsSquare (k*h)

variable {a b d g : ℕ → ℕ} {n i x r c k z : ℕ}

theorem square_gap (k x z : ℕ) (hx : 1 < x) (hne : k^2*z ≠ x^2)
    (hlo : x^2 < k^2*z+x) (hhi : k^2*z < x^2+x) : ¬ IsSquare z := by
  rintro ⟨w, rfl⟩
  have eq : k^2*(w*w) = (k*w)^2 := by ring
  rw [eq] at hne hlo hhi
  rcases lt_trichotomy (k*w) x with h|h|h
  · have hu := Nat.pow_le_pow_left (show k*w + 1 ≤ x by omega) 2
    have hg := Nat.pow_le_pow_left (show k*w ≤ x-1 by omega) 2
    have hs := Nat.sub_add_cancel (by omega : 1 ≤ x)
    nlinarith [congrArg (fun u : ℕ => u^2) hs]
  · exact hne (by rw [h])
  · nlinarith [Nat.pow_le_pow_left (show x+1 ≤ k*w by omega) 2]

theorem pair_test (hr : 0 < r) (hc : 0 < c) (hne : r^2 ≠ 4*c)
    (hb : r^2 + 4*c < x) : PairFree (x*(x+r)) (x*(x+r)+c) := by
  have hx : 1 < x := by omega
  have hk : c^2 < x*(x+r) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · apply square_gap 2 (2*x+r) <;> nlinarith
  · apply square_gap 2 (2*x+r)
    · omega
    · intro he
      apply hne
      nlinarith
    · nlinarith
    · nlinarith
  · apply square_gap 2 (2*(x*(x+r))+c) <;> nlinarith

theorem Prefix.small_discriminant (h : Prefix a b d g n) (hi : i < n) (ha : 2 ≤ a i) :
    (g i * a (i+1))^2 ≠ 4 * shift a g i := by
  have hcop : (a i).Coprime (g i * a (i+1)) := by
    have ht : (a i).gcd (g i * a (i+1)) ∣ b i := by
      apply (Nat.dvd_add_iff_left (Nat.gcd_dvd_right _ _)).mpr
      rw [← h.num i hi]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have hd := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ht
    rw [(h.red _ hi.le).gcd_eq_one] at hd
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one hd)
  intro he
  have hd : a i ∣ (g i * a (i+1))^2 := by
    rw [he, shift]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have := (hcop.pow_right 2).eq_one_of_dvd hd
  omega

theorem Prefix.K_eq (h : Prefix a b d g n) (hi : i < n) :
    K a b g i = b i * (b i + g i * a (i+1)) := by
  rw [K, mul_assoc, ← h.den i hi, ← h.num i hi]
  ring

theorem Prefix.H_eq (h : Prefix a b d g n) (hi : i+1 < n) :
    H a d g i = K a b g i + shift a g i := by
  rw [H, mul_assoc, h.num _ hi, mul_add]
  rfl

/-- Both classes are nontrivial and their product is nontrivial. -/
theorem Prefix.free_pair (h : Prefix a b d g n) (hi : i+1 < n) (ha : 2 ≤ a i)
    (hb : (g i * a (i+1))^2 + 4 * shift a g i < b i) :
    PairFree (K a b g i) (H a d g i) := by
  have hi' : i < n := by omega
  rw [h.H_eq hi, h.K_eq hi']
  have hr := Nat.mul_pos (h.gpos i hi') (h.apos _ hi')
  have hc : 0 < shift a g i := Nat.mul_pos (Nat.mul_pos (h.apos i hi'.le) (h.gpos i hi'))
    (Nat.mul_pos (h.gpos _ hi) (h.apos _ hi))
  exact pair_test hr hc (h.small_discriminant hi' ha) hb

/-- A signed version of the gap test using an integral scaling. -/
lemma signed_gap {m t : ℤ} (hlo : 0 < |m^2 * (z:ℤ) - t^2|)
    (hhi : |m^2 * (z:ℤ) - t^2| < t) : ¬ IsSquare z := by
  rintro ⟨w, rfl⟩
  push_cast at hlo hhi
  have he : m^2 * ((w:ℤ)*w) = |m*w|^2 := by rw [sq_abs]; ring
  rw [he] at hlo hhi
  have hh := abs_nonneg (m*(w:ℤ))
  rcases lt_trichotomy |m*(w:ℤ)| t with h|h|h
  · have h₁ : |m*(w:ℤ)| ≤ t-1 := by omega
    have h₂ := (abs_lt.mp hhi).1
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (add_nonneg hh (hh.trans h₁))]
  · rw [h, sub_self, abs_zero] at hlo
    omega
  · have h₁ : t+1 ≤ |m*(w:ℤ)| := by omega
    have h₂ := (abs_lt.mp hhi).2
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (add_nonneg hh (by omega : 0 ≤ t+1))]

/-- Exact coefficient conditions for the cubic gap test. -/
def Fits (X t s c d : ℤ) : Prop :=
  let E := 4*c-s
  |E| < X ∧ 0 < |E^2*s| ∧ |E^2*s| < X ∧ |256*d - 16*E*s - 4*E^2| + 1 ≤ t

/-- The candidate square root after scaling is (8X + 4c - s)t. The
remainder is linear in X and its nonzero constant term has size below X. -/
theorem cubic_test {X t s c d A : ℤ} (ht : t^2 = 4*X+s)
    (hZ : A^2*(z:ℤ) = X*(X^2+c*X+d)) (hf : Fits X t s c d) : ¬ IsSquare z := by
  let E := 4*c-s
  let P := 256*d - 16*E*s - 4*E^2
  let J := E^2*s
  change |E| < X ∧ 0 < |J| ∧ |J| < X ∧ |P| + 1 ≤ t at hf
  obtain ⟨he, hj, hj', hp⟩ := hf
  have heq : (16*A)^2*(z:ℤ) - ((8*X+E)*t)^2 = P*X-J := by
    rw [mul_pow, mul_assoc, hZ, mul_pow, ht]
    unfold P J E
    ring
  have hjn := abs_pos.mp hj
  have hjb := abs_lt.mp hj'
  have heb := abs_lt.mp he
  have hpn := abs_nonneg P
  apply signed_gap (m := 16*A) (t := (8*X+E)*t)
  · rw [heq]
    apply abs_pos.mpr
    intro h
    have h₁ := sub_eq_zero.mp h
    rcases lt_trichotomy P 0 with h₂|h₂|h₂
    · have h₃ := mul_le_mul_of_nonneg_right (show P ≤ -1 by omega) (hj.trans hj').le
      rw [h₁, neg_one_mul] at h₃
      omega
    · rw [h₂, zero_mul] at h₁
      omega
    · have h₃ := mul_le_mul_of_nonneg_right (show 1 ≤ P by omega) (hj.trans hj').le
      rw [h₁, one_mul] at h₃
      omega
  · rw [heq]
    have h₁ := abs_sub (P*X) J
    rw [abs_mul, abs_of_pos (hj.trans hj')] at h₁
    have h₂ := mul_le_mul_of_nonneg_right hp (hj.trans hj').le
    have h₃ := mul_le_mul_of_nonneg_right (show X ≤ 8*X+E by omega) (by omega : 0 ≤ t)
    nlinarith only [h₁, h₂, h₃, hj']

/-- Cancellation of a nonzero square in the natural numbers. -/
theorem cancel_square {A : ℕ} (ha : 0 < A) (hs : IsSquare (A^2 * z)) : IsSquare z := by
  obtain ⟨w, hw⟩ := (isSquare_iff_exists_sq _).mp hs
  by_cases hw' : w = 0
  · have hz : z = 0 := by simpa [hw', ha.ne'] using hw
    exact hz.symm ▸ IsSquare.zero
  have hd : A^2 ∣ w^2 := ⟨z, hw.symm⟩
  have hv := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 ha.ne') (pow_ne_zero 2 hw')).mpr hd
  rw [Nat.factorization_pow, Nat.factorization_pow] at hv
  have hd' : A ∣ w := by
    apply (Nat.factorization_le_iff_dvd ha.ne' hw').mp
    intro p
    have hp := hv p
    simp only [Finsupp.smul_apply, smul_eq_mul] at hp
    omega
  obtain ⟨m, rfl⟩ := hd'
  rw [mul_pow] at hw
  exact (isSquare_iff_exists_sq _).mpr ⟨m, Nat.eq_of_mul_eq_mul_left (by positivity) hw⟩

theorem Prefix.nextK (h : Prefix a b d g n) (hi : i+1 < n) :
    (a i * g i)^2 * K a b g (i+1) = K a b g i * H a d g i := by
  rw [K, K, H]
  calc
    _ = (a i*g i)^2 * a (i+1) * (g (i+1)*b (i+2)) := by ring
    _ = _ := by rw [← h.den _ hi]; ring

/-- The seven nonsquare tests for three classes. -/
def TripleFree (k h w : ℕ) : Prop :=
  PairFree k h ∧ ¬IsSquare w ∧ ¬IsSquare (k*w) ∧ ¬IsSquare (h*w) ∧ ¬IsSquare (k*h*w)

lemma fits_of_bound {X t s c d R : ℤ} (hs : s ≠ 0) (he : 4*c-s ≠ 0)
    (hd : 0 ≤ d) (hsu : |s| ≤ R) (heu : |4*c-s| ≤ R)
    (hb : R^3 < X) (ht : 256*d+20*R^2+1 ≤ t) : Fits X t s c d := by
  let E := 4*c-s
  change E ≠ 0 at he
  change |E| ≤ R at heu
  have hr : 0 < R := (abs_pos.mpr hs).trans_le hsu
  have hr' : R ≤ R^3 := by
    have hm : 1 ≤ R^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hm hr.le]
  have h₂ : |E^2| ≤ R^2 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs E]
    exact pow_le_pow_left₀ (abs_nonneg E) heu 2
  have h₃ : |E*s| ≤ R^2 := by
    rw [abs_mul, sq]
    exact mul_le_mul heu hsu (abs_nonneg _) hr.le
  refine ⟨heu.trans_lt (hr'.trans_lt hb), abs_pos.mpr (mul_ne_zero (pow_ne_zero 2 he) hs),
    ?_, ?_⟩
  · change |E^2*s| < X
    rw [abs_mul]
    rw [pow_succ] at hb
    exact lt_of_le_of_lt (mul_le_mul h₂ hsu (abs_nonneg _) (sq_nonneg _)) hb
  · change |256*d-16*E*s-4*E^2| + 1 ≤ t
    have hu := (abs_sub (256*d-16*E*s) (4*E^2)).trans
      (add_le_add_left (abs_sub (256*d) (16*E*s)) _)
    rw [abs_mul (256:ℤ), abs_of_nonneg hd, mul_assoc 16 E s, abs_mul (16:ℤ),
      abs_mul (4:ℤ)] at hu
    norm_num only [abs_of_pos (by decide : (0:ℤ) < 256),
      abs_of_pos (by decide : (0:ℤ) < 16), abs_of_pos (by decide : (0:ℤ) < 4)] at hu
    rw [mul_assoc 16 E s]
    linarith only [hu, h₂, h₃, ht]

lemma mixed_pair_test {A h w D : ℕ} (hr : 0 < r) (hne : r^2 ≠ 4*c)
    (hk : k = x*(x+r)) (hh : h = k+c) (hw : A^2*w = k*h + D)
    (hb : (r^2+4*c)^3 + 20*(r^2+4*c)^2 + 256*D + 1 < x) :
    ¬IsSquare (k*w) ∧ ¬IsSquare (h*w) := by
  zify at hr hne hk hh hw hb
  let R := (r:ℤ)^2 + 4*c
  let t := 2*(x:ℤ)+r
  change R^3+20*R^2+256*D+1 < (x:ℤ) at hb
  have hr2 : 0 < (r:ℤ)^2 := by positivity
  have hR : 0 < R := by unfold R; positivity
  have hx : R^3 < (x:ℤ) := by nlinarith [sq_nonneg R]
  have hX : 1 < (x:ℤ) := by have : 0 < R^3 := by positivity
                            omega
  have hk' : R^3 < (k:ℤ) := by nlinarith
  have hh' : R^3 < (h:ℤ) := by omega
  have ht : 256*(D:ℤ)+20*R^2+1 ≤ t := by
    unfold t
    have : 0 < R^3 := by positivity
    omega
  have h₁ : |(r:ℤ)^2| ≤ R := by rw [abs_of_pos hr2]; unfold R; omega
  have h₂ : |4*(c:ℤ)-(r:ℤ)^2| ≤ R := by rw [abs_le]; unfold R; omega
  have h₃ : |(r:ℤ)^2-4*c| ≤ R := by rw [abs_sub_comm]; exact h₂
  have ht' : t^2 = 4*(k:ℤ)+(r:ℤ)^2 := by unfold t; rw [hk]; ring
  constructor
  · apply cubic_test (A := A) ht' _ (fits_of_bound (c := c) hr2.ne'
      (by omega) (by positivity) h₁ h₂ hk' ht)
    push_cast
    rw [mul_left_comm, hw, hh]
    ring
  · have ht'' : t^2 = 4*(h:ℤ)+((r:ℤ)^2-4*c) := by linarith only [ht', hh]
    apply cubic_test (A := A) ht'' _ (fits_of_bound (c := -(c:ℤ)) (by omega)
      (by omega) (by positivity) h₃ (by ring_nf; simpa using h₁) hh' ht)
    push_cast
    rw [mul_left_comm, hw, hh]
    ring

/-- A sufficient explicit size condition involving only local parameters. -/
def Room (a b g : ℕ → ℕ) (i : ℕ) : Prop :=
  let R := (g i*a (i+1))^2 + 4*shift a g i
  R^3 + 20*R^2 + 256*((a i*g i)^2 * shift a g (i+1)) + 1 < b i

/-- Independence of the three consecutive square classes Kᵢ₊₁, hᵢ₊₁, hᵢ₊₂.
Here the functions K, H use the zero-based index i of the input step. -/
theorem Prefix.free_triple (h : Prefix a b d g n) (hi : i+2 < n)
    (ha : 2 ≤ a i) (ha' : 2 ≤ a (i+1)) (hb : Room a b g i)
    (hb' : (g (i+1)*a (i+2))^2 + 4*shift a g (i+1) < b (i+1)) :
    TripleFree (K a b g i) (H a d g i) (H a d g (i+1)) := by
  have hi' : i+1 < n := by omega
  have hi₀ : i < n := by omega
  let R := (g i*a (i+1))^2 + 4*shift a g i
  let D := (a i*g i)^2 * shift a g (i+1)
  change R^3 + 20*R^2 + 256*D + 1 < b i at hb
  have hr := Nat.mul_pos (h.gpos i hi₀) (h.apos _ hi₀)
  have hb₀ : R < b i := by
    have hr' : 0 < R := by unfold R; positivity
    have hl : R^1 ≤ R^3 := Nat.pow_le_pow_right hr' (by decide)
    rw [pow_one] at hl
    omega
  have h₀ := h.free_pair hi' ha hb₀
  have h₁ := h.free_pair hi ha' hb'
  have hw : (a i*g i)^2 * H a d g (i+1) = K a b g i * H a d g i + D := by
    rw [h.H_eq hi, mul_add, h.nextK hi']
  have hx := mixed_pair_test hr (h.small_discriminant hi₀ ha) (h.K_eq hi₀) (h.H_eq hi') hw hb
  refine ⟨h₀, h₁.2.1, hx.1, hx.2, ?_⟩
  intro hs
  rw [← h.nextK hi', mul_assoc] at hs
  exact h₁.2.2 (cancel_square (Nat.mul_pos (h.apos i hi₀.le) (h.gpos i hi₀)) hs)

/-- Binary bit length for a positive initial numerator. -/
def bits (A : ℕ) := Nat.log 2 A + 1

/-- An explicit onset depending doubly logarithmically on the numerator. -/
def onset (A : ℕ) := 10 + Nat.log 2 (bits A)

private theorem exp_scale (i A : ℕ) (hi : onset A ≤ i) :
    10 + 9*(i+bits A+3) ≤ 2^(i-1) := by
  unfold onset at hi
  have aux (j : ℕ) (hj : 8 ≤ j) : 9*j+55 ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      omega
  have h₁ := aux (i-2) (by omega)
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (bits A)
  have h₃ : 16 * 2^(Nat.log 2 (bits A)+1) ≤ 2^(i-2) := by
    rw [show 16 = (2:ℕ)^4 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [show i-1 = i-2+1 by omega, pow_succ]
  omega

private theorem Prefix.input_bound (h : Prefix a b d g n) (hi : onset (a 0) ≤ i)
    (hd : 5 ≤ d 0) {j : ℕ} (hj : j < n) (hij : i ≤ j) :
    1024 * (2^(i+bits (a 0)+3))^9 < b j := by
  have ht := exp_scale _ _ hi
  unfold onset at hi
  have he := Nat.pow_le_pow_right (by decide : 0 < 2)
    (ht.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show i-1 ≤ j-1 by omega)))
  rw [pow_add, pow_mul'] at he
  have hl := h.label_growth (i := j-1) hd (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hl
  have hu : d j < b j + 2 := by
    by_contra! hle
    have hx := Nat.mul_le_mul_left (a j) hle
    rw [mul_add, h.num j hj] at hx
    nlinarith only [hx, h.gap j hj, Nat.le_mul_of_pos_left (b j) (h.apos j hj.le)]
  norm_num at he
  have : 0 < 2^(2^(j-1)) := by positivity
  omega

private theorem Prefix.local_bound (h : Prefix a b d g n)
    {j : ℕ} (hj : j < n) (hji : j ≤ i+2) :
    a j ≤ 2^(i+bits (a 0)+3) ∧ g j ≤ 2^(i+bits (a 0)+3) ∧ g j*a (j+1) ≤ 2^(i+bits (a 0)+3) := by
  have hc := h.take hj.le
  have h₁ : a j ≤ 2^j * a 0 := (Nat.le_mul_of_pos_left _ hc.cost_pos).trans hc.budget
  have h₂ : 2*a j ≤ 2^(i+bits (a 0)+3) := by
    calc
      _ ≤ 2*(2^j*2^(bits (a 0))) :=
        Nat.mul_le_mul_left _ (h₁.trans (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide) (a 0)).le))
      _ = 2^(j+bits (a 0)+1) := by rw [pow_succ', pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ := h.gap j hj
  have h₄ : g j ≤ g j*a (j+1) := Nat.le_mul_of_pos_right (g j) (h.apos _ hj)
  omega

private theorem Prefix.shift_bound (h : Prefix a b d g n)
    {j : ℕ} (hj : j+1 < n) (hji : j ≤ i+1) :
    shift a g j ≤ (2^(i+bits (a 0)+3))^3 := by
  obtain ⟨h₁,h₂,_⟩ := h.local_bound (j := j) (by omega) (show j ≤ i+2 by omega)
  have h₃ := (h.local_bound hj (show j+1 ≤ i+2 by omega)).2.2
  rw [shift, pow_succ _ 2, sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃

private theorem Prefix.rad_bound (h : Prefix a b d g n)
    {j : ℕ} (hj : j+1 < n) (hji : j ≤ i+1) :
    (g j*a (j+1))^2 + 4*shift a g j ≤ 5*(2^(i+bits (a 0)+3))^3 := by
  have h₁ := (h.local_bound (j := j) (by omega) (show j ≤ i+2 by omega)).2.2
  have h₂ := h.shift_bound hj hji
  have h₃ := (Nat.pow_le_pow_left h₁ 2).trans
    (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 3))
  omega

private theorem threshold_bound {R D M : ℕ} (hM : 0 < M) (hR : R ≤ 5*M^3) (hD : D ≤ M^7) :
    R^3 + 20*R^2 + 256*D + 1 ≤ 1024*M^9 := by
  have h₂ := Nat.pow_le_pow_left hR 2
  have h₃ := Nat.pow_le_pow_left hR 3
  rw [mul_pow, ← pow_mul] at h₂ h₃
  norm_num at h₂ h₃
  have h₄ := Nat.pow_le_pow_right hM (by decide : 6 ≤ 9)
  have h₅ := Nat.pow_le_pow_right hM (by decide : 7 ≤ 9)
  have h₆ : 0 < M^9 := by positivity
  omega

/-- No asymptotic hypothesis, growth cap or bound on cancellation. -/
theorem Prefix.late_triple (h : Prefix a b d g n) (hd : 5 ≤ d 0) (hi : i+2 < n)
    (hi₀ : onset (a 0) ≤ i) (ha : 2 ≤ a i) (ha' : 2 ≤ a (i+1)) :
    TripleFree (K a b g i) (H a d g i) (H a d g (i+1)) := by
  have hi' : i+1 < n := by omega
  have hi'' : i < n := by omega
  have h₁ := h.input_bound hi₀ hd hi'' le_rfl
  have h₂ := h.input_bound hi₀ hd hi' (by omega)
  let M : ℕ := 2^(i+bits (a 0)+3)
  have hM : 0 < M := by unfold M; positivity
  have h₃ := h.rad_bound hi' (show i ≤ i+1 by omega)
  have h₄ := h.rad_bound hi (show i+1 ≤ i+1 from le_rfl)
  obtain ⟨h₅, h₆, _⟩ := h.local_bound hi'' (show i ≤ i+2 by omega)
  have h₇ := h.shift_bound hi (show i+1 ≤ i+1 from le_rfl)
  have hD : (a i*g i)^2 * shift a g (i+1) ≤ M^7 := by
    calc
      _ ≤ (M*M)^2 * M^3 := Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.mul_le_mul h₅ h₆) 2) h₇
      _ = M^7 := by ring
  apply h.free_triple hi ha ha'
  · exact (threshold_bound hM h₃ hD).trans_lt h₁
  · refine h₄.trans_lt (lt_of_le_of_lt ?_ h₂)
    have h₈ := Nat.pow_le_pow_right hM (by decide : 3 ≤ 9)
    unfold M at h₈
    omega

/-- At an odd step with a positive successor of odd denominator the
input numerator cannot be one. -/
theorem Prefix.at_least_two (h : Prefix a b d g n) (hi : i < n)
    (hb : Odd (b i)) (hd : Odd (d i)) : 2 ≤ a i := by
  have ha := h.apos i hi.le
  by_contra! hn
  have he := h.num i hi
  have ht := h.gap i hi
  rw [show a i = 1 by omega, one_mul] at he
  have hp : 0 < g i * a (i+1) := Nat.mul_pos (h.gpos i hi) (h.apos _ hi)
  have ho := Nat.odd_iff.mp hb
  have ho' := Nat.odd_iff.mp hd
  omega

/-- Every sufficiently late three-step window of every positive odd
prefix gives three independent square classes. -/
theorem Prefix.odd_late_triple (h : Prefix a b d g n) (hd : 5 ≤ d 0)
    (odd : ∀ j < n, Odd (b j) ∧ Odd (d j))
    (hi : i+2 < n) (hi₀ : onset (a 0) ≤ i) :
    TripleFree (K a b g i) (H a d g i) (H a d g (i+1)) := by
  have hu (j : ℕ) (hj : j < n) := h.at_least_two hj (odd j hj).1 (odd j hj).2
  exact h.late_triple hd hi hi₀ (hu i (by omega)) (hu (i+1) (by omega))

end OddGreedy.Source

#print axioms OddGreedy.Source.pair_test
#print axioms OddGreedy.Source.Prefix.free_pair
#print axioms OddGreedy.Source.cubic_test
#print axioms OddGreedy.Source.mixed_pair_test
#print axioms OddGreedy.Source.Prefix.free_triple
#print axioms OddGreedy.Source.Prefix.late_triple
#print axioms OddGreedy.Source.Prefix.odd_late_triple
