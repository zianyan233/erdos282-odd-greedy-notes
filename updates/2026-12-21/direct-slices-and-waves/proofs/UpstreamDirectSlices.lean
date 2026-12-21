import GlobalUnconditionalCore

/-!
# Direct Unconditional Master 3-Step & 4-Step Theorems and High-Density Slices for Erdős #282

Working directly on `Erdos282.greedyUnitFractionRem { n | Odd n }` with **zero**
trajectory-shape hypotheses (conditions on the input rational `(a : ℚ) / b` with `Odd b` only),
this module proves:

1. **Composable Unconditional Odd-Greedy Step Engine (`OddAbove`)**:
   Tracks deletion of previously chosen odd denominators monotonically via `OddAbove L A`,
   proving strict denominator increase and disjointness automatically.
2. **Master Unconditional 3-Step & 4-Step Termination Theorems**:
   - `erdos_282_three_step_master`: exact 3-step termination (`rem 0 ≠ 0`, `rem 1 ≠ 0`,
     `∀ t ≥ 2, rem t = 0`, `=ᶠ[atTop] 0`).
   - `erdos_282_four_step_master`: exact 4-step termination (`rem 0, 1, 2 ≠ 0`,
     `∀ t ≥ 3, rem t = 0`, `=ᶠ[atTop] 0`).
3. **Universal All-Odd-Numerator Sharp 3-Step & 3-Coprime Even-Numerator Exact 4-Step Families**:
   - Every odd numerator `a ≥ 3` (`a % 4 = 3` and `a % 4 = 1`) admits an explicit infinite
     coprime progression of odd denominators terminating in the theoretical minimum of 3 steps.
   - Every even numerator `a ≥ 2` coprime to `3` (`a % 6 = 2` and `a % 6 = 4`) admits an
     explicit infinite coprime progression of odd denominators terminating in exact 4 steps.
4. **High-Density Unconditional Arithmetic Slices & Kernel-Verified Residue Counts**:
   - `3 / b`: `200 / 210 = 20 / 21` (`95.238%`) of all reduced odd `b > 3` (`7 / 10` in sharp
     3 steps, `53 / 210` in exact 5 steps), and `305 / 315 = 61 / 63` (`96.825%`) of all odd `b > 3`.
   - `2 / b`: `600 / 630 = 20 / 21` (`95.238%`) of all odd `b ≥ 3` (including `b = 3`;
     `2 / 3` in 2 steps, `2 / 15` in exact 4 steps, `16 / 105` in exact 6 steps).
   - `4 / b`: `320 / 420 = 16 / 21` (`76.190%`) of all odd `b ≥ 5` in at most 4 steps.
-/

namespace OddGreedy.DirectSlices

open Filter Set Erdos282 OddGreedy.GlobalCore

/- ## Section 1. Composable Unconditional Odd-Greedy Step Engine -/

/-- Set invariant capturing `{ n | Odd n }` after deleting finitely many odd choices `≤ L`. -/
def OddAbove (L : ℕ) (A : Set ℕ) : Prop :=
  (∀ n ∈ A, Odd n) ∧ (∀ n, Odd n → L < n → n ∈ A)

lemma oddAbove_zero : OddAbove 0 { n | Odd n } :=
  ⟨fun _ hn => hn, fun _ hn _ => hn⟩

lemma oddAbove_erase {L d : ℕ} {A : Set ℕ} (hA : OddAbove L A) (hL : L < d) :
    OddAbove d (A \ {d}) := by
  refine ⟨fun n hn => hA.1 n hn.1, fun n ho hdn => ⟨hA.2 n ho (hL.trans hdn), ?_⟩⟩
  simp only [mem_singleton_iff]
  exact hdn.ne'

lemma greedy_one_step_above {L b : ℕ} {A : Set ℕ}
    (hA : OddAbove L A) (hb_odd : Odd b) (hL : L < b) (t : ℕ) :
    greedyUnitFractionRem A (1 / (b : ℚ)) t = 0 := by
  have hb_pos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le L) hL
  exact greedy_unit_mem_eq_zero hb_pos (hA.2 b hb_odd hL) t

lemma sInf_oddAbove_eq {L a b d : ℕ} {A : Set ℕ}
    (hA : OddAbove L A) (ha : 0 < a) (_hb : 0 < b)
    (hd_odd : Odd d) (hL : L < d) (hlo : b ≤ a * d) (hhi : a * d < b + 2 * a) :
    sInf { n | n ∈ A ∧ 1 / ((a : ℚ) / b) ≤ (n : ℚ) } = d := by
  let S : Set ℕ := { n | n ∈ A ∧ 1 / ((a : ℚ) / b) ≤ (n : ℚ) }
  have hdS : d ∈ S := by
    refine ⟨hA.2 d hd_odd hL, ?_⟩
    rw [one_div_div, div_le_iff₀ (by positivity)]
    exact_mod_cast (show b ≤ d * a by rw [mul_comm]; exact hlo)
  apply le_antisymm (Nat.sInf_le hdS)
  obtain ⟨hmA, hm_ge⟩ := Nat.sInf_mem ⟨d, hdS⟩
  rw [one_div_div, div_le_iff₀ (by positivity)] at hm_ge
  have hbm : b ≤ sInf S * a := by exact_mod_cast hm_ge
  have hm_odd : Odd (sInf S) := hA.1 _ hmA
  by_contra! hlt
  have ho1 := Nat.odd_iff.mp hm_odd
  have ho2 := Nat.odd_iff.mp hd_odd
  have hle2 : sInf S + 2 ≤ d := by omega
  have hmul : a * (sInf S + 2) ≤ a * d := Nat.mul_le_mul_left a hle2
  rw [mul_add, mul_comm a 2] at hmul
  have hbm' : b ≤ a * sInf S := by rw [mul_comm]; exact hbm
  omega

/-- Single exact odd-greedy step from `OddAbove L A`, allowing optional constant cancellation. -/
lemma greedy_step_above {L a b d a' b' : ℕ} {A : Set ℕ}
    (hA : OddAbove L A) (ha : 0 < a) (hb : 0 < b)
    (hd_odd : Odd d) (hL : L < d) (hlo : b < a * d) (hhi : a * d < b + 2 * a)
    (ha' : 0 < a') (hb' : 0 < b') (heq : (a * d - b) * b' = a' * (b * d)) :
    OddAbove d (A \ {d}) ∧
      greedyUnitFractionRem A ((a : ℚ) / b) 0 = (a' : ℚ) / b' ∧
      greedyUnitFractionRem A ((a : ℚ) / b) 0 ≠ 0 ∧
      ∀ t, greedyUnitFractionRem A ((a : ℚ) / b) (t + 1) =
        greedyUnitFractionRem (A \ {d}) ((a' : ℚ) / b') t := by
  have hd_pos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le L) hL
  have hx_pos : (0 : ℚ) < (a : ℚ) / b := by positivity
  have hx_not_le : ¬ ((a : ℚ) / b ≤ 0) := not_le.mpr hx_pos
  have hsInf : sInf { n | n ∈ A ∧ 1 / ((a : ℚ) / b) ≤ (n : ℚ) } = d :=
    sInf_oddAbove_eq hA ha hb hd_odd hL hlo.le hhi
  have hrem_eq : ((a : ℚ) / b) - 1 / (d : ℚ) = (a' : ℚ) / b' := by
    have hb_ne : (b : ℚ) ≠ 0 := by positivity
    have hd_ne : (d : ℚ) ≠ 0 := by positivity
    have hb'_ne : (b' : ℚ) ≠ 0 := by positivity
    have hbd_ne : (b : ℚ) * d ≠ 0 := mul_ne_zero hb_ne hd_ne
    rw [div_sub_div _ _ hb_ne hd_ne, mul_one, div_eq_div_iff hbd_ne hb'_ne]
    have hsub_q : (a : ℚ) * d - b = ((a * d - b : ℕ) : ℚ) := by
      rw [Nat.cast_sub hlo.le, Nat.cast_mul]
    rw [hsub_q]
    exact_mod_cast heq
  have h0 : greedyUnitFractionRem A ((a : ℚ) / b) 0 = (a' : ℚ) / b' := by
    conv_lhs => unfold greedyUnitFractionRem
    rw [if_neg hx_not_le]
    change (a : ℚ) / b - 1 / ((sInf { n | n ∈ A ∧ 1 / ((a : ℚ) / b) ≤ (n : ℚ) } : ℕ) : ℚ) = _
    rw [hsInf, hrem_eq]
  have hne : (a' : ℚ) / b' ≠ 0 := (by positivity : (0 : ℚ) < (a' : ℚ) / b').ne'
  refine ⟨oddAbove_erase hA hL, h0, by rw [h0]; exact hne, fun t => ?_⟩
  conv_lhs => unfold greedyUnitFractionRem
  rw [if_neg hx_not_le]
  change greedyUnitFractionRem
    (A \ {sInf { n | n ∈ A ∧ 1 / ((a : ℚ) / b) ≤ (n : ℚ) }})
    ((a : ℚ) / b - 1 / ((sInf { n | n ∈ A ∧ 1 / ((a : ℚ) / b) ≤ (n : ℚ) } : ℕ) : ℚ)) t = _
  rw [hsInf, hrem_eq]

/-- Automatic strict denominator increase `d < d'` whenever `a * d < 2 * b`. -/
lemma next_above_of_lt_two_mul {a b d a' b' d' : ℕ}
    (hlo : b < a * d) (h2b : a * d < 2 * b) (ha' : 0 < a')
    (heq : (a * d - b) * b' = a' * (b * d)) (hlo' : b' ≤ a' * d') :
    d < d' := by
  have hd_pos : 0 < d := by
    by_contra! h0
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hlo
    omega
  let r := a * d - b
  have hr_lt : r < b := by dsimp [r]; omega
  have h1 : a' * (r * d) < a' * (b * d) :=
    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hr_lt hd_pos) ha'
  have h2 : a' * (b * d) ≤ a' * (r * d') := by
    calc a' * (b * d) = r * b' := heq.symm
      _ ≤ r * (a' * d') := Nat.mul_le_mul_left r hlo'
      _ = a' * (r * d') := by ring
  have h3 : r * d < r * d' := lt_of_mul_lt_mul_left (h1.trans_le h2) (Nat.zero_le a')
  exact lt_of_mul_lt_mul_left h3 (Nat.zero_le r)

/-- Automatic propagation `2 * a' < b'` after any proper odd step with `a * d < 2 * b`. -/
lemma two_mul_lt_next_den {a b d a' b' : ℕ}
    (hab : a < b) (hd_odd : Odd d) (hlo : b < a * d) (h2b : a * d < 2 * b)
    (ha' : 0 < a') (heq : (a * d - b) * b' = a' * (b * d)) :
    2 * a' < b' := by
  have hd3 : 3 ≤ d := by
    have hd_gt1 : 1 < d := by
      by_contra! h1
      have : a * d ≤ a * 1 := Nat.mul_le_mul_left a h1
      omega
    have := Nat.odd_iff.mp hd_odd
    omega
  let r := a * d - b
  have hr_lt : r < b := by dsimp [r]; omega
  have h2r : 2 * r < b * d := by
    calc 2 * r < 2 * b := Nat.mul_lt_mul_of_pos_left hr_lt (by decide)
      _ < 3 * b := by omega
      _ = b * 3 := by ring
      _ ≤ b * d := Nat.mul_le_mul_left b hd3
  have hmul : r * (2 * a') < r * b' := by
    calc r * (2 * a') = a' * (2 * r) := by ring
      _ < a' * (b * d) := Nat.mul_lt_mul_of_pos_left h2r ha'
      _ = r * b' := heq.symm
  exact lt_of_mul_lt_mul_left hmul (Nat.zero_le r)

/- ## Section 2. Master Unconditional 2-Step, 3-Step & 4-Step Termination Theorems -/

/-- Exact 2-step termination from `OddAbove L A`. -/
theorem greedy_two_step_above {L a b d₁ : ℕ} {A : Set ℕ}
    (hA : OddAbove L A) (ha : 0 < a) (hb_odd : Odd b) (hd₁_odd : Odd d₁)
    (hL : L < d₁) (hlo : b < a * d₁) (hhi : a * d₁ < b + 2 * a)
    (h2b : a * d₁ < 2 * b) (hdvd : (a * d₁ - b) ∣ b * d₁) :
    greedyUnitFractionRem A ((a : ℚ) / b) 0 ≠ 0 ∧
      ∀ t ≥ 1, greedyUnitFractionRem A ((a : ℚ) / b) t = 0 := by
  have hb_pos : 0 < b := by have := Nat.odd_iff.mp hb_odd; omega
  have hd₁_pos : 0 < d₁ := Nat.lt_of_le_of_lt (Nat.zero_le L) hL
  obtain ⟨d₂, hd₂_eq⟩ := hdvd
  have hd₂_pos : 0 < d₂ := by
    by_contra! h0
    have hd0 : d₂ = 0 := by omega
    rw [hd0, mul_zero] at hd₂_eq
    have := Nat.mul_pos hb_pos hd₁_pos
    omega
  have hd₂_odd : Odd d₂ :=
    (hb_odd.mul hd₁_odd).of_dvd_nat ⟨a * d₁ - b, by rw [hd₂_eq, mul_comm]⟩
  have heq : (a * d₁ - b) * d₂ = 1 * (b * d₁) := by rw [one_mul, hd₂_eq]
  obtain ⟨hA₁, _, hne0, hstep⟩ :=
    greedy_step_above hA ha hb_pos hd₁_odd hL hlo hhi zero_lt_one hd₂_pos heq
  have hd₁_lt_d₂ : d₁ < d₂ :=
    next_above_of_lt_two_mul hlo h2b zero_lt_one heq (by omega : d₂ ≤ 1 * d₂)
  refine ⟨hne0, fun t ht => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [hstep u]
  simpa using greedy_one_step_above hA₁ hd₂_odd hd₁_lt_d₂ u

/-- Exact 3-step termination from `OddAbove L A`. -/
theorem greedy_three_step_above {L a b d₁ d₂ : ℕ} {A : Set ℕ}
    (hA : OddAbove L A) (ha : 0 < a) (hab : a < b) (hb_odd : Odd b)
    (hd₁_odd : Odd d₁) (hL : L < d₁)
    (hlo₁ : b < a * d₁) (hhi₁ : a * d₁ < b + 2 * a) (h2b₁ : a * d₁ < 2 * b)
    (hd₂_odd : Odd d₂)
    (hlo₂ : b * d₁ < (a * d₁ - b) * d₂)
    (hhi₂ : (a * d₁ - b) * d₂ < b * d₁ + 2 * (a * d₁ - b))
    (hdvd : ((a * d₁ - b) * d₂ - b * d₁) ∣ b * d₁ * d₂) :
    greedyUnitFractionRem A ((a : ℚ) / b) 0 ≠ 0 ∧
      greedyUnitFractionRem A ((a : ℚ) / b) 1 ≠ 0 ∧
      ∀ t ≥ 2, greedyUnitFractionRem A ((a : ℚ) / b) t = 0 := by
  let r₁ := a * d₁ - b
  let B₁ := b * d₁
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; omega
  have hb_pos : 0 < b := by omega
  have hd₁_pos : 0 < d₁ := Nat.lt_of_le_of_lt (Nat.zero_le L) hL
  have hB₁_pos : 0 < B₁ := Nat.mul_pos hb_pos hd₁_pos
  have hB₁_odd : Odd B₁ := hb_odd.mul hd₁_odd
  have heq₁ : (a * d₁ - b) * B₁ = r₁ * (b * d₁) := rfl
  obtain ⟨hA₁, _, hne0, hstep₁⟩ :=
    greedy_step_above hA ha hb_pos hd₁_odd hL hlo₁ hhi₁ hr₁_pos hB₁_pos heq₁
  have hd₁_lt_d₂ : d₁ < d₂ :=
    next_above_of_lt_two_mul hlo₁ h2b₁ hr₁_pos heq₁ hlo₂.le
  have h2r₁_lt_B₁ : 2 * r₁ < B₁ :=
    two_mul_lt_next_den hab hd₁_odd hlo₁ h2b₁ hr₁_pos heq₁
  have h2B₁ : r₁ * d₂ < 2 * B₁ := by
    dsimp [r₁, B₁] at h2r₁_lt_B₁ ⊢
    omega
  obtain ⟨hne1, hzero₂⟩ :=
    greedy_two_step_above hA₁ hr₁_pos hB₁_odd hd₂_odd hd₁_lt_d₂ hlo₂ hhi₂ h2B₁ hdvd
  refine ⟨hne0, by rw [hstep₁ 0]; exact hne1, fun t ht => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [hstep₁ u]
  exact hzero₂ u (by omega)

/-- Exact 4-step termination from `OddAbove L A`. -/
theorem greedy_four_step_above {L a b d₁ d₂ d₃ : ℕ} {A : Set ℕ}
    (hA : OddAbove L A) (ha : 0 < a) (hab : a < b) (hb_odd : Odd b)
    (hd₁_odd : Odd d₁) (hL : L < d₁)
    (hlo₁ : b < a * d₁) (hhi₁ : a * d₁ < b + 2 * a) (h2b₁ : a * d₁ < 2 * b)
    (hd₂_odd : Odd d₂)
    (hlo₂ : b * d₁ < (a * d₁ - b) * d₂)
    (hhi₂ : (a * d₁ - b) * d₂ < b * d₁ + 2 * (a * d₁ - b))
    (hd₃_odd : Odd d₃)
    (hlo₃ : b * d₁ * d₂ < ((a * d₁ - b) * d₂ - b * d₁) * d₃)
    (hhi₃ : ((a * d₁ - b) * d₂ - b * d₁) * d₃ <
      b * d₁ * d₂ + 2 * ((a * d₁ - b) * d₂ - b * d₁))
    (hdvd : (((a * d₁ - b) * d₂ - b * d₁) * d₃ - b * d₁ * d₂) ∣ b * d₁ * d₂ * d₃) :
    greedyUnitFractionRem A ((a : ℚ) / b) 0 ≠ 0 ∧
      greedyUnitFractionRem A ((a : ℚ) / b) 1 ≠ 0 ∧
      greedyUnitFractionRem A ((a : ℚ) / b) 2 ≠ 0 ∧
      ∀ t ≥ 3, greedyUnitFractionRem A ((a : ℚ) / b) t = 0 := by
  let r₁ := a * d₁ - b
  let B₁ := b * d₁
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; omega
  have hb_pos : 0 < b := by omega
  have hd₁_pos : 0 < d₁ := Nat.lt_of_le_of_lt (Nat.zero_le L) hL
  have hB₁_pos : 0 < B₁ := Nat.mul_pos hb_pos hd₁_pos
  have hB₁_odd : Odd B₁ := hb_odd.mul hd₁_odd
  have heq₁ : (a * d₁ - b) * B₁ = r₁ * (b * d₁) := rfl
  obtain ⟨hA₁, _, hne0, hstep₁⟩ :=
    greedy_step_above hA ha hb_pos hd₁_odd hL hlo₁ hhi₁ hr₁_pos hB₁_pos heq₁
  have hd₁_lt_d₂ : d₁ < d₂ :=
    next_above_of_lt_two_mul hlo₁ h2b₁ hr₁_pos heq₁ hlo₂.le
  have h2r₁_lt_B₁ : 2 * r₁ < B₁ :=
    two_mul_lt_next_den hab hd₁_odd hlo₁ h2b₁ hr₁_pos heq₁
  have hr₁_lt_B₁ : r₁ < B₁ := by omega
  have h2B₁ : r₁ * d₂ < 2 * B₁ := by
    dsimp [r₁, B₁] at h2r₁_lt_B₁ ⊢
    omega
  obtain ⟨hne1, hne2, hzero₃⟩ :=
    greedy_three_step_above hA₁ hr₁_pos hr₁_lt_B₁ hB₁_odd hd₂_odd hd₁_lt_d₂
      hlo₂ hhi₂ h2B₁ hd₃_odd hlo₃ hhi₃ hdvd
  refine ⟨hne0, by rw [hstep₁ 0]; exact hne1, by rw [hstep₁ 1]; exact hne2, fun t ht => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [hstep₁ u]
  exact hzero₃ u (by omega)

/-- **Master Unconditional 3-Step Divisibility Criterion for `Erdos282`**:
Directly on `greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b)` with zero trajectory hypotheses,
proving strict denominator increase and exact 3-step termination (`t ≥ 2`). -/
theorem erdos_282_three_step_master {a b d₁ d₂ : ℕ}
    (ha : 0 < a) (hab : a < b) (hb_odd : Odd b)
    (hd₁_odd : Odd d₁) (hlo₁ : b < a * d₁) (hhi₁ : a * d₁ < b + 2 * a) (h2b₁ : a * d₁ < 2 * b)
    (hd₂_odd : Odd d₂)
    (hlo₂ : b * d₁ < (a * d₁ - b) * d₂)
    (hhi₂ : (a * d₁ - b) * d₂ < b * d₁ + 2 * (a * d₁ - b))
    (hdvd : ((a * d₁ - b) * d₂ - b * d₁) ∣ b * d₁ * d₂) :
    ((a : ℚ) / b) ∈ Set.Ioo 0 1 ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) 0 ≠ 0 ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) 1 ≠ 0 ∧
      (∀ t ≥ 2, greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) t = 0) ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) =ᶠ[atTop] 0 := by
  have hb_pos : 0 < b := by omega
  have hd₁_pos : 0 < d₁ := by
    by_contra! h0
    have hd0 : d₁ = 0 := by omega
    rw [hd0, mul_zero] at hlo₁
    omega
  have hx_ioo : ((a : ℚ) / b) ∈ Set.Ioo 0 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    exact_mod_cast hab
  obtain ⟨hne0, hne1, hall⟩ :=
    greedy_three_step_above oddAbove_zero ha hab hb_odd hd₁_odd hd₁_pos
      hlo₁ hhi₁ h2b₁ hd₂_odd hlo₂ hhi₂ hdvd
  exact ⟨hx_ioo, hne0, hne1, hall, eventually_atTop.mpr ⟨2, hall⟩⟩

/-- **Master Unconditional 4-Step Divisibility Criterion for `Erdos282`**:
Directly on `greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b)` with zero trajectory hypotheses,
proving strict denominator increase and exact 4-step termination (`t ≥ 3`). -/
theorem erdos_282_four_step_master {a b d₁ d₂ d₃ : ℕ}
    (ha : 0 < a) (hab : a < b) (hb_odd : Odd b)
    (hd₁_odd : Odd d₁) (hlo₁ : b < a * d₁) (hhi₁ : a * d₁ < b + 2 * a) (h2b₁ : a * d₁ < 2 * b)
    (hd₂_odd : Odd d₂)
    (hlo₂ : b * d₁ < (a * d₁ - b) * d₂)
    (hhi₂ : (a * d₁ - b) * d₂ < b * d₁ + 2 * (a * d₁ - b))
    (hd₃_odd : Odd d₃)
    (hlo₃ : b * d₁ * d₂ < ((a * d₁ - b) * d₂ - b * d₁) * d₃)
    (hhi₃ : ((a * d₁ - b) * d₂ - b * d₁) * d₃ <
      b * d₁ * d₂ + 2 * ((a * d₁ - b) * d₂ - b * d₁))
    (hdvd : (((a * d₁ - b) * d₂ - b * d₁) * d₃ - b * d₁ * d₂) ∣ b * d₁ * d₂ * d₃) :
    ((a : ℚ) / b) ∈ Set.Ioo 0 1 ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) 0 ≠ 0 ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) 1 ≠ 0 ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) 2 ≠ 0 ∧
      (∀ t ≥ 3, greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) t = 0) ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) =ᶠ[atTop] 0 := by
  have hb_pos : 0 < b := by omega
  have hd₁_pos : 0 < d₁ := by
    by_contra! h0
    have hd0 : d₁ = 0 := by omega
    rw [hd0, mul_zero] at hlo₁
    omega
  have hx_ioo : ((a : ℚ) / b) ∈ Set.Ioo 0 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    exact_mod_cast hab
  obtain ⟨hne0, hne1, hne2, hall⟩ :=
    greedy_four_step_above oddAbove_zero ha hab hb_odd hd₁_odd hd₁_pos
      hlo₁ hhi₁ h2b₁ hd₂_odd hlo₂ hhi₂ hd₃_odd hlo₃ hhi₃ hdvd
  exact ⟨hx_ioo, hne0, hne1, hne2, hall, eventually_atTop.mpr ⟨3, hall⟩⟩

/- ## Section 3. Universal All-Odd-Numerator Sharp 3-Step Infinite Families -/

/-- **Universal Odd Numerator `a ≡ 3 (mod 4)` Sharp 3-Step Family**:
Every `a / (2 * a * k + a - 2)` with `a % 4 = 3` and `1 ≤ k` is reduced, fails at steps 1 and 2,
and terminates at step 3 (`t ≥ 2`), attaining the theoretical minimum of `odd_num_gt_one_no_two_step`. -/
theorem erdos_282_odd_three_mod_four_sharp {a k : ℕ} (ha_mod : a % 4 = 3) (hk : 1 ≤ k) :
    let b := 2 * a * k + a - 2
    Nat.Coprime a b ∧ Odd b ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) 0 ≠ 0 ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) 1 ≠ 0 ∧
      (∀ t ≥ 2, greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) t = 0) ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) =ᶠ[atTop] 0 := by
  dsimp only
  let r := a / 4
  have ha_eq : a = 4 * r + 3 := by dsimp [r]; omega
  let b := 2 * a * k + a - 2
  let d₁ := 2 * k + 1
  let d₂ := 2 * ((4 * r + 3) * k * k + (4 * r + 2) * k + r) + 1
  have h2ak : 2 * a ≤ 2 * a * k := Nat.le_mul_of_pos_right (2 * a) (by omega)
  have hb_eq : b = 2 * (4 * r + 3) * k + 4 * r + 1 := by
    dsimp [b]
    rw [ha_eq]
    omega
  have hb_odd : Odd b := ⟨(4 * r + 3) * k + 2 * r, by rw [hb_eq]; ring⟩
  have hd₁_odd : Odd d₁ := ⟨k, rfl⟩
  have hd₂_odd : Odd d₂ := ⟨(4 * r + 3) * k * k + (4 * r + 2) * k + r, rfl⟩
  have had₁ : a * d₁ = b + 2 := by
    rw [hb_eq, ha_eq]
    dsimp [d₁]
    ring
  have hcop : Nat.Coprime a b := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    let g := Nat.gcd a b
    have hg_a : g ∣ a := Nat.gcd_dvd_left a b
    have hg_b : g ∣ b := Nat.gcd_dvd_right a b
    have hg_ad : g ∣ a * d₁ := dvd_mul_of_dvd_left hg_a d₁
    rw [had₁] at hg_ad
    have hg_two : g ∣ 2 := (Nat.dvd_add_iff_right hg_b).mpr hg_ad
    have ha_odd : Odd a := by rw [Nat.odd_iff]; omega
    have hg_odd : Odd g := ha_odd.of_dvd_nat hg_a
    have hg_le : g ≤ 2 := Nat.le_of_dvd (by decide) hg_two
    have := Nat.odd_iff.mp hg_odd
    omega
  have hr₁ : a * d₁ - b = 2 := by omega
  have h2d₂ : 2 * d₂ = b * d₁ + 1 := by
    rw [hb_eq]
    dsimp [d₁, d₂]
    ring
  have hlo₁ : b < a * d₁ := by omega
  have hhi₁ : a * d₁ < b + 2 * a := by omega
  have h2b₁ : a * d₁ < 2 * b := by dsimp [b] at had₁ ⊢; omega
  have hlo₂ : b * d₁ < (a * d₁ - b) * d₂ := by rw [hr₁, h2d₂]; omega
  have hhi₂ : (a * d₁ - b) * d₂ < b * d₁ + 2 * (a * d₁ - b) := by rw [hr₁, h2d₂]; omega
  have hdvd : ((a * d₁ - b) * d₂ - b * d₁) ∣ b * d₁ * d₂ := by
    rw [hr₁, h2d₂, show b * d₁ + 1 - b * d₁ = 1 by omega]
    exact one_dvd _
  obtain ⟨_, hne0, hne1, hall, hev⟩ :=
    erdos_282_three_step_master (by omega) (by dsimp [b]; omega) hb_odd hd₁_odd
      hlo₁ hhi₁ h2b₁ hd₂_odd hlo₂ hhi₂ hdvd
  exact ⟨hcop, hb_odd, hne0, hne1, hall, hev⟩

/-- **Universal Odd Numerator `a ≡ 1 (mod 4)` (`a ≥ 5`) Sharp 3-Step Family**:
Every `a / (6 * a * k + 3 * a - 2)` with `a % 4 = 1`, `5 ≤ a`, and `k : ℕ` is reduced,
fails at steps 1 and 2, and terminates at step 3 (`t ≥ 2`). -/
theorem erdos_282_odd_one_mod_four_sharp {a : ℕ} (ha_mod : a % 4 = 1) (ha5 : 5 ≤ a) (k : ℕ) :
    let b := 6 * a * k + 3 * a - 2
    Nat.Coprime a b ∧ Odd b ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) 0 ≠ 0 ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) 1 ≠ 0 ∧
      (∀ t ≥ 2, greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) t = 0) ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) =ᶠ[atTop] 0 := by
  dsimp only
  let r := a / 4
  have ha_eq : a = 4 * r + 1 := by dsimp [r]; omega
  let b := 6 * a * k + 3 * a - 2
  let d₁ := 6 * k + 3
  let d₂ := 2 * (9 * (4 * r + 1) * k * k + (36 * r + 6) * k + 9 * r + 1) + 1
  have hb_eq : b = 6 * (4 * r + 1) * k + 12 * r + 1 := by
    have hsum : 6 * a * k + 3 * a = 6 * (4 * r + 1) * k + 12 * r + 3 := by rw [ha_eq]; ring
    dsimp [b]
    rw [hsum]
    omega
  have hb_odd : Odd b := ⟨3 * (4 * r + 1) * k + 6 * r, by rw [hb_eq]; ring⟩
  have hd₁_odd : Odd d₁ := ⟨3 * k + 1, by dsimp [d₁]; omega⟩
  have hd₂_odd : Odd d₂ := ⟨9 * (4 * r + 1) * k * k + (36 * r + 6) * k + 9 * r + 1, rfl⟩
  have had₁ : a * d₁ = b + 2 := by
    rw [hb_eq, ha_eq]
    dsimp [d₁]
    ring
  have hcop : Nat.Coprime a b := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    let g := Nat.gcd a b
    have hg_a : g ∣ a := Nat.gcd_dvd_left a b
    have hg_b : g ∣ b := Nat.gcd_dvd_right a b
    have hg_ad : g ∣ a * d₁ := dvd_mul_of_dvd_left hg_a d₁
    rw [had₁] at hg_ad
    have hg_two : g ∣ 2 := (Nat.dvd_add_iff_right hg_b).mpr hg_ad
    have ha_odd : Odd a := by rw [Nat.odd_iff]; omega
    have hg_odd : Odd g := ha_odd.of_dvd_nat hg_a
    have hg_le : g ≤ 2 := Nat.le_of_dvd (by decide) hg_two
    have := Nat.odd_iff.mp hg_odd
    omega
  have hr₁ : a * d₁ - b = 2 := by omega
  have h2d₂ : 2 * d₂ = b * d₁ + 3 := by
    rw [hb_eq]
    dsimp [d₁, d₂]
    ring
  have hlo₁ : b < a * d₁ := by omega
  have hhi₁ : a * d₁ < b + 2 * a := by omega
  have h2b₁ : a * d₁ < 2 * b := by dsimp [b] at had₁ ⊢; omega
  have hlo₂ : b * d₁ < (a * d₁ - b) * d₂ := by rw [hr₁, h2d₂]; omega
  have hhi₂ : (a * d₁ - b) * d₂ < b * d₁ + 2 * (a * d₁ - b) := by rw [hr₁, h2d₂]; omega
  have hdvd : ((a * d₁ - b) * d₂ - b * d₁) ∣ b * d₁ * d₂ := by
    rw [hr₁, h2d₂, show b * d₁ + 3 - b * d₁ = 3 by omega]
    have hd₃ : 3 ∣ d₁ := ⟨2 * k + 1, by dsimp [d₁]; omega⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd₃ b) d₂
  obtain ⟨_, hne0, hne1, hall, hev⟩ :=
    erdos_282_three_step_master (by omega) (by dsimp [b]; omega) hb_odd hd₁_odd
      hlo₁ hhi₁ h2b₁ hd₂_odd hlo₂ hhi₂ hdvd
  exact ⟨hcop, hb_odd, hne0, hne1, hall, hev⟩

/-- **Unified Sharp 3-Step Existence for Every Odd Numerator `a ≥ 3`**:
For every odd `a ≥ 3` and every threshold `M : ℕ`, there exists an arbitrarily large odd `b > M`
coprime to `a` such that `(a : ℚ) / b` terminates in the sharp minimum of 3 steps. -/
theorem erdos_282_every_odd_num_sharp_three_step {a : ℕ} (ha_odd : Odd a) (ha3 : 3 ≤ a) (M : ℕ) :
    ∃ b : ℕ, M < b ∧ Odd b ∧ Nat.Coprime a b ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) 0 ≠ 0 ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) 1 ≠ 0 ∧
      (∀ t ≥ 2, greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) t = 0) ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) =ᶠ[atTop] 0 := by
  have hmod : a % 4 = 3 ∨ a % 4 = 1 := by
    have := Nat.odd_iff.mp ha_odd
    omega
  rcases hmod with h3 | h1
  · let k := M + 1
    obtain ⟨hcop, hb_odd, h0, hstep1, hall, hev⟩ :=
      erdos_282_odd_three_mod_four_sharp h3 (show 1 ≤ k by dsimp [k]; omega)
    have hgt : M < 2 * a * k + a - 2 := by
      have : 6 * k ≤ 2 * a * k := Nat.mul_le_mul_right k (by omega)
      dsimp [k] at this ⊢
      omega
    exact ⟨2 * a * k + a - 2, hgt, hb_odd, hcop, h0, hstep1, hall, hev⟩
  · have ha5 : 5 ≤ a := by omega
    let k := M + 1
    obtain ⟨hcop, hb_odd, h0, hstep1, hall, hev⟩ := erdos_282_odd_one_mod_four_sharp h1 ha5 k
    have hgt : M < 6 * a * k + 3 * a - 2 := by
      have : 30 * k ≤ 6 * a * k := Nat.mul_le_mul_right k (by omega)
      dsimp [k] at this ⊢
      omega
    exact ⟨6 * a * k + 3 * a - 2, hgt, hb_odd, hcop, h0, hstep1, hall, hev⟩

/- ## Section 4. Modular State-Machine DAG & High-Density Slices for `3/b`, `2/b`, `4/b` -/

/-- Node `a = 6`: `6 / B` with `B % 12 = 11` and `7 ∣ B` terminates in 2 steps from `OddAbove L A`. -/
lemma six_div_eleven_seven_above {L B : ℕ} {A : Set ℕ}
    (hA : OddAbove L A) (hB_odd : Odd B) (_hB12 : 12 ≤ B) (hLB : 6 * L ≤ B)
    (hmod : B % 12 = 11) (h7 : 7 ∣ B) :
    greedyUnitFractionRem A ((6 : ℚ) / B) 0 ≠ 0 ∧
      ∀ t ≥ 1, greedyUnitFractionRem A ((6 : ℚ) / B) t = 0 := by
  obtain ⟨d, h6d⟩ : ∃ d, 6 * d = B + 7 := ⟨(B + 7) / 6, by omega⟩
  have hd_odd : Odd d := by rw [Nat.odd_iff]; omega
  have hdvd : (6 * d - B) ∣ B * d := by
    rw [show 6 * d - B = 7 by omega]
    exact dvd_mul_of_dvd_left h7 d
  obtain ⟨hne0, hzero⟩ :=
    greedy_two_step_above (a := 6) (b := B) (d₁ := d) hA (by decide) hB_odd hd_odd
      (by omega) (by omega) (by omega) (by omega) hdvd
  push_cast at hne0 hzero
  exact ⟨hne0, hzero⟩

/-- Node `a = 2`: `2 / B` with `B % 12 ∈ {1, 3, 5, 9}` terminates in 2 steps from `OddAbove L A`. -/
lemma two_div_two_step_above {L B : ℕ} {A : Set ℕ}
    (hA : OddAbove L A) (hB_odd : Odd B) (hB4 : 4 ≤ B) (hLB : 2 * L ≤ B)
    (hmod : B % 12 = 1 ∨ B % 12 = 3 ∨ B % 12 = 5 ∨ B % 12 = 9) :
    greedyUnitFractionRem A ((2 : ℚ) / B) 0 ≠ 0 ∧
      ∀ t ≥ 1, greedyUnitFractionRem A ((2 : ℚ) / B) t = 0 := by
  have hsplit : B % 4 = 1 ∨ B % 12 = 3 := by omega
  rcases hsplit with h1 | h3
  · obtain ⟨d, h2d⟩ : ∃ d, 2 * d = B + 1 := ⟨(B + 1) / 2, by omega⟩
    have hd_odd : Odd d := by rw [Nat.odd_iff]; omega
    have hdvd : (2 * d - B) ∣ B * d := by
      rw [show 2 * d - B = 1 by omega]
      exact one_dvd _
    obtain ⟨hne0, hzero⟩ :=
      greedy_two_step_above (a := 2) (b := B) (d₁ := d) hA (by decide) hB_odd hd_odd
        (by omega) (by omega) (by omega) (by omega) hdvd
    push_cast at hne0 hzero
    exact ⟨hne0, hzero⟩
  · obtain ⟨d, h2d⟩ : ∃ d, 2 * d = B + 3 := ⟨(B + 3) / 2, by omega⟩
    have hd_odd : Odd d := by rw [Nat.odd_iff]; omega
    have h3B : 3 ∣ B := ⟨B / 3, by omega⟩
    have hdvd : (2 * d - B) ∣ B * d := by
      rw [show 2 * d - B = 3 by omega]
      exact dvd_mul_of_dvd_left h3B d
    obtain ⟨hne0, hzero⟩ :=
      greedy_two_step_above (a := 2) (b := B) (d₁ := d) hA (by decide) hB_odd hd_odd
        (by omega) (by omega) (by omega) (by omega) hdvd
    push_cast at hne0 hzero
    exact ⟨hne0, hzero⟩

/-- Node `a = 5`: `5 / B` terminates in exact 3 steps across the three modular branches
`B % 30 ∈ {9, 11, 21}` and `(B % 30 = 29 ∧ 7 ∣ B)`. -/
lemma five_div_three_step_above {L B : ℕ} {A : Set ℕ}
    (hA : OddAbove L A) (hB_odd : Odd B) (hB10 : 10 ≤ B) (hLB : 5 * L ≤ B)
    (hmod : (B % 30 = 11 ∨ B % 30 = 21) ∨ B % 30 = 9 ∨ (B % 30 = 29 ∧ 7 ∣ B)) :
    greedyUnitFractionRem A ((5 : ℚ) / B) 0 ≠ 0 ∧
      greedyUnitFractionRem A ((5 : ℚ) / B) 1 ≠ 0 ∧
      ∀ t ≥ 2, greedyUnitFractionRem A ((5 : ℚ) / B) t = 0 := by
  have hB_pos : 0 < B := by omega
  rcases hmod with h11_21 | h9 | ⟨h29, h7B⟩
  · obtain ⟨d, h5d⟩ : ∃ d, 5 * d = B + 4 := ⟨(B + 4) / 5, by omega⟩
    have hd_odd : Odd d := by rw [Nat.odd_iff]; omega
    have hd_pos : 0 < d := by omega
    let B₁ := B * d
    have hB₁_pos : 0 < B₁ := Nat.mul_pos hB_pos hd_pos
    have hB₁_odd : Odd B₁ := hB_odd.mul hd_odd
    have heq : (5 * d - B) * B₁ = 4 * (B * d) := by
      rw [show 5 * d - B = 4 by omega]
    obtain ⟨hA₁, _, hne0, hstep⟩ :=
      greedy_step_above (a := 5) (b := B) (d := d) (a' := 4) (b' := B₁)
        hA (by decide) hB_pos hd_odd (by omega)
        (by omega) (by omega) (by decide) hB₁_pos heq
    push_cast at hne0 hstep
    have hB₁_mod8 : B₁ % 8 = 1 := by
      let q := B / 10
      have hBq : B = 10 * q + 1 := by dsimp [q]; omega
      have hdq : d = 2 * q + 1 := by omega
      have hprod : B₁ = 4 * (q * (5 * q + 3)) + 1 := by dsimp [B₁]; rw [hBq, hdq]; ring
      have hq_even : (q * (5 * q + 3)) % 2 = 0 := by
        have hq2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
        rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod 5]
        rcases hq2 with hq | hq <;> simp [hq]
      omega
    have h3_B₁ : 3 ∣ B₁ := by
      rcases h11_21 with h11 | h21
      · have h3d : 3 ∣ d := ⟨d / 3, by omega⟩
        exact dvd_mul_of_dvd_right h3d B
      · have h3B : 3 ∣ B := ⟨B / 3, by omega⟩
        exact dvd_mul_of_dvd_left h3B d
    obtain ⟨d₂, h4d₂⟩ : ∃ d₂, 4 * d₂ = B₁ + 3 := ⟨(B₁ + 3) / 4, by omega⟩
    have hd₂_odd : Odd d₂ := by rw [Nat.odd_iff]; omega
    have h4d_le_B₁ : 4 * d ≤ B₁ := Nat.mul_le_mul_right d (by omega : 4 ≤ B)
    have h10_le_B₁ : 10 ≤ B₁ := by
      calc 10 ≤ B * 1 := by omega
        _ ≤ B * d := Nat.mul_le_mul_left B hd_pos
    have hdvd₂ : (4 * d₂ - B₁) ∣ B₁ * d₂ := by
      rw [show 4 * d₂ - B₁ = 3 by omega]
      exact dvd_mul_of_dvd_left h3_B₁ d₂
    obtain ⟨hne1, hzero⟩ :=
      greedy_two_step_above (a := 4) (b := B₁) (d₁ := d₂)
        hA₁ (by decide) hB₁_odd hd₂_odd (by omega)
        (by omega) (by omega) (by omega) hdvd₂
    push_cast at hne1 hzero
    refine ⟨hne0, by rw [hstep 0]; exact hne1, fun t ht => ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [hstep u]
    exact hzero u (by omega)
  · obtain ⟨q, hBq⟩ : ∃ q, B = 30 * q + 9 := ⟨B / 30, by omega⟩
    let d := 6 * q + 3
    have h5d : 5 * d = B + 6 := by dsimp [d]; omega
    have hd_odd : Odd d := ⟨3 * q + 1, by dsimp [d]; omega⟩
    let B' := (10 * q + 3) * d
    have hB'_eq : B' = 4 * (15 * q * q + 12 * q + 2) + 1 := by
      dsimp [B', d]
      ring
    have hB'_pos : 0 < B' := by omega
    have hB'_odd : Odd B' := ⟨2 * (15 * q * q + 12 * q + 2), by rw [hB'_eq]; ring⟩
    have heq : (5 * d - B) * B' = 2 * (B * d) := by
      rw [show 5 * d - B = 6 by omega]
      dsimp [B']
      rw [hBq]
      ring
    obtain ⟨hA₁, _, hne0, hstep⟩ :=
      greedy_step_above (a := 5) (b := B) (d := d) (a' := 2) (b' := B')
        hA (by decide) hB_pos hd_odd (by dsimp [d]; omega)
        (by dsimp [d]; omega) (by dsimp [d]; omega) (by decide) hB'_pos heq
    push_cast at hne0 hstep
    have h2d_le_B' : 2 * d ≤ B' := Nat.mul_le_mul_right d (by omega : 2 ≤ 10 * q + 3)
    have hB'_mod12 : B' % 12 = 1 ∨ B' % 12 = 3 ∨ B' % 12 = 5 ∨ B' % 12 = 9 := by
      have : B' % 4 = 1 := by omega
      omega
    obtain ⟨hne1, hzero⟩ :=
      two_div_two_step_above hA₁ hB'_odd (by omega) h2d_le_B' hB'_mod12
    refine ⟨hne0, by rw [hstep 0]; exact hne1, fun t ht => ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [hstep u]
    exact hzero u (by omega)
  · obtain ⟨d, h5d⟩ : ∃ d, 5 * d = B + 6 := ⟨(B + 6) / 5, by omega⟩
    have hd_odd : Odd d := by rw [Nat.odd_iff]; omega
    have hd_pos : 0 < d := by omega
    let B₁ := B * d
    have hB₁_pos : 0 < B₁ := Nat.mul_pos hB_pos hd_pos
    have hB₁_odd : Odd B₁ := hB_odd.mul hd_odd
    have heq : (5 * d - B) * B₁ = 6 * (B * d) := by
      rw [show 5 * d - B = 6 by omega]
    obtain ⟨hA₁, _, hne0, hstep⟩ :=
      greedy_step_above (a := 5) (b := B) (d := d) (a' := 6) (b' := B₁)
        hA (by decide) hB_pos hd_odd (by omega)
        (by omega) (by omega) (by decide) hB₁_pos heq
    push_cast at hne0 hstep
    have hB₁_mod12 : B₁ % 12 = 11 := by
      let q := B / 30
      have hBq : B = 30 * q + 29 := by dsimp [q]; omega
      have hdq : d = 6 * q + 7 := by omega
      have hB₁_3 : B₁ % 3 = 2 := by
        simp [B₁, Nat.mul_mod, show B % 3 = 2 by omega, show d % 3 = 1 by omega]
      have hB₁_4 : B₁ % 4 = 3 := by
        have hq2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
        rcases hq2 with h0 | h1
        · simp [B₁, Nat.mul_mod, show B % 4 = 1 by omega, show d % 4 = 3 by omega]
        · simp [B₁, Nat.mul_mod, show B % 4 = 3 by omega, show d % 4 = 1 by omega]
      omega
    have h7_B₁ : 7 ∣ B₁ := dvd_mul_of_dvd_left h7B d
    have h6d_le_B₁ : 6 * d ≤ B₁ := Nat.mul_le_mul_right d (by omega : 6 ≤ B)
    have h12_le_B₁ : 12 ≤ B₁ := by
      have hd3 : 3 ≤ d := by omega
      calc 12 ≤ 10 * 3 := by decide
        _ ≤ B * d := Nat.mul_le_mul hB10 hd3
    obtain ⟨hne1, hzero⟩ :=
      six_div_eleven_seven_above hA₁ hB₁_odd h12_le_B₁ h6d_le_B₁ hB₁_mod12 h7_B₁
    refine ⟨hne0, by rw [hstep 0]; exact hne1, fun t ht => ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [hstep u]
    exact hzero u (by omega)

/-- Node `a = 4`, `B % 8 = 7`, branch 1 (`5 ∣ B * ((B + 5) / 4)`): exact 2 steps. -/
lemma four_div_seven_five_dvd_above {L B : ℕ} {A : Set ℕ}
    (hA : OddAbove L A) (hB_odd : Odd B) (hB7 : 7 ≤ B) (hLB : 4 * L ≤ B)
    (hmod8 : B % 8 = 7) (h5 : 5 ∣ B * ((B + 5) / 4)) :
    greedyUnitFractionRem A ((4 : ℚ) / B) 0 ≠ 0 ∧
      ∀ t ≥ 1, greedyUnitFractionRem A ((4 : ℚ) / B) t = 0 := by
  generalize hd_def : (B + 5) / 4 = d at h5
  have h4d : 4 * d = B + 5 := by subst hd_def; omega
  clear hd_def
  have hd_odd : Odd d := by rw [Nat.odd_iff]; omega
  have hdvd : (4 * d - B) ∣ B * d := by
    rw [show 4 * d - B = 5 by omega]
    exact h5
  obtain ⟨hne0, hzero⟩ :=
    greedy_two_step_above (a := 4) (b := B) (d₁ := d) hA (by decide) hB_odd hd_odd
      (by omega) (by omega) (by omega) (by omega) hdvd
  push_cast at hne0 hzero
  exact ⟨hne0, hzero⟩

/-- Node `a = 4`, `B % 8 = 7`, branch 2 (reduces to `five_div_three_step_above`): exact 4 steps. -/
lemma four_div_seven_four_step_above {L B : ℕ} {A : Set ℕ}
    (hA : OddAbove L A) (hB_odd : Odd B) (hB7 : 7 ≤ B) (hLB : 4 * L ≤ B)
    (hmod8 : B % 8 = 7)
    (hB₁_mod :
      let B₁ := B * ((B + 5) / 4)
      (B₁ % 30 = 11 ∨ B₁ % 30 = 21) ∨ B₁ % 30 = 9 ∨ (B₁ % 30 = 29 ∧ 7 ∣ B₁)) :
    greedyUnitFractionRem A ((4 : ℚ) / B) 0 ≠ 0 ∧
      greedyUnitFractionRem A ((4 : ℚ) / B) 1 ≠ 0 ∧
      greedyUnitFractionRem A ((4 : ℚ) / B) 2 ≠ 0 ∧
      ∀ t ≥ 3, greedyUnitFractionRem A ((4 : ℚ) / B) t = 0 := by
  dsimp only at hB₁_mod
  generalize hd_def : (B + 5) / 4 = d at hB₁_mod
  have h4d : 4 * d = B + 5 := by subst hd_def; omega
  clear hd_def
  have hd_odd : Odd d := by rw [Nat.odd_iff]; omega
  have hd3 : 3 ≤ d := by omega
  let B₁ := B * d
  have hB₁_pos : 0 < B₁ := Nat.mul_pos (by omega) (by omega)
  have hB₁_odd : Odd B₁ := hB_odd.mul hd_odd
  have heq : (4 * d - B) * B₁ = 5 * (B * d) := by
    rw [show 4 * d - B = 5 by omega]
  obtain ⟨hA₁, _, hne0, hstep⟩ :=
    greedy_step_above (a := 4) (b := B) (d := d) (a' := 5) (b' := B₁)
      hA (by decide) (by omega) hd_odd (by omega)
      (by omega) (by omega) (by decide) hB₁_pos heq
  push_cast at hne0 hstep
  have h10_le_B₁ : 10 ≤ B₁ := by
    calc 10 ≤ 7 * 3 := by decide
      _ ≤ B * d := Nat.mul_le_mul hB7 hd3
  have h5d_le_B₁ : 5 * d ≤ B₁ := Nat.mul_le_mul_right d (by omega : 5 ≤ B)
  obtain ⟨hne1, hne2, hzero⟩ :=
    five_div_three_step_above hA₁ hB₁_odd h10_le_B₁ h5d_le_B₁ hB₁_mod
  refine ⟨hne0, by rw [hstep 0]; exact hne1, by rw [hstep 1]; exact hne2, fun t ht => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [hstep u]
  exact hzero u (by omega)

/-- Node `a = 3`, `B % 6 = 1`: exact 3 steps from `OddAbove L A`. -/
lemma three_div_one_mod_six_above {L B : ℕ} {A : Set ℕ}
    (hA : OddAbove L A) (hB_odd : Odd B) (hB5 : 5 ≤ B) (hLB : 3 * L ≤ B)
    (hmod6 : B % 6 = 1) :
    greedyUnitFractionRem A ((3 : ℚ) / B) 0 ≠ 0 ∧
      greedyUnitFractionRem A ((3 : ℚ) / B) 1 ≠ 0 ∧
      ∀ t ≥ 2, greedyUnitFractionRem A ((3 : ℚ) / B) t = 0 := by
  obtain ⟨d, h3d⟩ : ∃ d, 3 * d = B + 2 := ⟨(B + 2) / 3, by omega⟩
  have hd_odd : Odd d := by rw [Nat.odd_iff]; omega
  have hd3 : 3 ≤ d := by omega
  let B₁ := B * d
  have hB₁_pos : 0 < B₁ := Nat.mul_pos (by omega) (by omega)
  have hB₁_odd : Odd B₁ := hB_odd.mul hd_odd
  have heq : (3 * d - B) * B₁ = 2 * (B * d) := by
    rw [show 3 * d - B = 2 by omega]
  obtain ⟨hA₁, _, hne0, hstep⟩ :=
    greedy_step_above (a := 3) (b := B) (d := d) (a' := 2) (b' := B₁)
      hA (by decide) (by omega) hd_odd (by omega)
      (by omega) (by omega) (by decide) hB₁_pos heq
  push_cast at hne0 hstep
  have hB₁_mod12 : B₁ % 12 = 1 ∨ B₁ % 12 = 3 ∨ B₁ % 12 = 5 ∨ B₁ % 12 = 9 := by
    let q := B / 6
    have hBq : B = 6 * q + 1 := by dsimp [q]; omega
    have hdq : d = 2 * q + 1 := by omega
    have hB₁_4 : B₁ % 4 = 1 := by
      have : B₁ = 4 * (3 * q * q + 2 * q) + 1 := by dsimp [B₁]; rw [hBq, hdq]; ring
      omega
    omega
  have h4_le_B₁ : 4 ≤ B₁ := by
    calc 4 ≤ 5 * 3 := by decide
      _ ≤ B * d := Nat.mul_le_mul hB5 hd3
  have h2d_le_B₁ : 2 * d ≤ B₁ := Nat.mul_le_mul_right d (by omega : 2 ≤ B)
  obtain ⟨hne1, hzero⟩ :=
    two_div_two_step_above hA₁ hB₁_odd h4_le_B₁ h2d_le_B₁ hB₁_mod12
  refine ⟨hne0, by rw [hstep 0]; exact hne1, fun t ht => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [hstep u]
  exact hzero u (by omega)

/-- Node `a = 4`, `B % 8 = 1`: terminates in at most 4 steps (`∀ t ≥ 3, rem t = 0`). -/
lemma four_div_one_mod_eight_above {L B : ℕ} {A : Set ℕ}
    (hA : OddAbove L A) (hB_odd : Odd B) (hB8 : 8 ≤ B) (hLB : 4 * L ≤ B)
    (hmod8 : B % 8 = 1) :
    ∀ t ≥ 3, greedyUnitFractionRem A ((4 : ℚ) / B) t = 0 := by
  obtain ⟨d, h4d⟩ : ∃ d, 4 * d = B + 3 := ⟨(B + 3) / 4, by omega⟩
  have hd_odd : Odd d := by rw [Nat.odd_iff]; omega
  have hd3 : 3 ≤ d := by omega
  let B₁ := B * d
  by_cases h3 : 3 ∣ B₁
  · have hdvd : (4 * d - B) ∣ B * d := by
      rw [show 4 * d - B = 3 by omega]
      exact h3
    obtain ⟨_, hzero⟩ :=
      greedy_two_step_above (a := 4) (b := B) (d₁ := d) hA (by decide) hB_odd hd_odd
        (by omega) (by omega) (by omega) (by omega) hdvd
    push_cast at hzero
    exact fun t ht => hzero t (by omega)
  · have hB₁_pos : 0 < B₁ := Nat.mul_pos (by omega) (by omega)
    have hB₁_odd : Odd B₁ := hB_odd.mul hd_odd
    have heq : (4 * d - B) * B₁ = 3 * (B * d) := by
      rw [show 4 * d - B = 3 by omega]
    obtain ⟨hA₁, _, _, hstep⟩ :=
      greedy_step_above (a := 4) (b := B) (d := d) (a' := 3) (b' := B₁)
        hA (by decide) (by omega) hd_odd (by omega)
        (by omega) (by omega) (by decide) hB₁_pos heq
    push_cast at hstep
    have hB₁_mod6 : B₁ % 6 = 1 := by
      let q := B / 8
      have hBq : B = 8 * q + 1 := by dsimp [q]; omega
      have hdq : d = 2 * q + 1 := by omega
      have hq3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hq3 with h0 | h1 | h2
      · have hB₁_3 : B₁ % 3 = 1 := by
          simp [B₁, Nat.mul_mod, show B % 3 = 1 by omega, show d % 3 = 1 by omega]
        have := Nat.odd_iff.mp hB₁_odd
        omega
      · exfalso
        apply h3
        have h3B : 3 ∣ B := ⟨B / 3, by omega⟩
        exact dvd_mul_of_dvd_left h3B d
      · have hB₁_3 : B₁ % 3 = 1 := by
          simp [B₁, Nat.mul_mod, show B % 3 = 2 by omega, show d % 3 = 2 by omega]
        have := Nat.odd_iff.mp hB₁_odd
        omega
    have h5_le_B₁ : 5 ≤ B₁ := by
      calc 5 ≤ 8 * 3 := by decide
        _ ≤ B * d := Nat.mul_le_mul hB8 hd3
    have h3d_le_B₁ : 3 * d ≤ B₁ := Nat.mul_le_mul_right d (by omega : 3 ≤ B)
    obtain ⟨_, _, hzero⟩ :=
      three_div_one_mod_six_above hA₁ hB₁_odd h5_le_B₁ h3d_le_B₁ hB₁_mod6
    intro t ht
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [hstep u]
    exact hzero u (by omega)

/-- Exact mod-360 congruence invariance of the two-step denominator transform for `3 / B`
when `B % 6 = 5`. -/
private lemma three_div_mod360_invariance {B : ℕ} (hmod6 : B % 6 = 5) :
    let d₁ := (B + 4) / 3
    let B₁ := B * d₁
    let d₂ := (B₁ + 5) / 4
    let B₂ := B₁ * d₂
    let r := B % 360
    let d₁' := (r + 4) / 3
    let B₁' := r * d₁'
    let d₂' := (B₁' + 5) / 4
    let B₂' := B₁' * d₂'
    B₁ % 8 = B₁' % 8 ∧ B₁ % 30 = B₁' % 30 ∧ B₂ % 30 = B₂' % 30 := by
  dsimp only
  let r := B % 360
  let d₁ := (B + 4) / 3
  let B₁ := B * d₁
  let d₁' := (r + 4) / 3
  let B₁' := r * d₁'
  have hr6 : r % 6 = 5 := by dsimp [r]; omega
  have hd₁_eq : d₁ = 120 * (B / 360) + d₁' := by dsimp [d₁, d₁', r]; omega
  have hd₁_120 : d₁ % 120 = d₁' % 120 := by rw [hd₁_eq]; omega
  have hB_120 : B % 120 = r % 120 := by dsimp [r]; omega
  have hB₁_120 : B₁ % 120 = B₁' % 120 := by
    dsimp [B₁, B₁']
    rw [Nat.mul_mod, hB_120, hd₁_120, ← Nat.mul_mod]
  have hB₁_8 : B₁ % 8 = B₁' % 8 := by omega
  have hB₁_30 : B₁ % 30 = B₁' % 30 := by omega
  have hr4 : r % 4 = 1 ∨ r % 4 = 3 := by omega
  have hB₁'_4 : B₁' % 4 = 3 := by
    have hd₁'_2 : d₁' % 2 = 1 := by dsimp [d₁']; omega
    have hd₁'_4 : d₁' % 4 = 1 ∨ d₁' % 4 = 3 := by omega
    have hsum : (r + d₁') % 4 = 0 := by
      have : 3 * d₁' = r + 4 := by dsimp [d₁']; omega
      omega
    rcases hr4 with h1 | h3 <;> rcases hd₁'_4 with hd1 | hd3
    · omega
    · simp [B₁', Nat.mul_mod, h1, hd3]
    · simp [B₁', Nat.mul_mod, h3, hd1]
    · omega
  have hB₁_4 : B₁ % 4 = 3 := by omega
  let d₂ := (B₁ + 5) / 4
  let d₂' := (B₁' + 5) / 4
  have hd₂_30 : d₂ % 30 = d₂' % 30 := by
    have h1 : d₂ = 30 * (B₁ / 120) + (B₁ % 120 + 5) / 4 := by dsimp [d₂]; omega
    have h2 : d₂' = 30 * (B₁' / 120) + (B₁' % 120 + 5) / 4 := by dsimp [d₂']; omega
    rw [h1, h2, hB₁_120]
    omega
  refine ⟨hB₁_8, hB₁_30, ?_⟩
  rw [Nat.mul_mod B₁ d₂, hB₁_30, hd₂_30, ← Nat.mul_mod]

private lemma three_div_fin360_table :
    ∀ r : Fin 360,
      let v := r.val
      let d₁' := (v + 4) / 3
      let B₁' := v * d₁'
      let d₂' := (B₁' + 5) / 4
      let B₂' := B₁' * d₂'
      (v % 6 = 5 → B₁' % 8 = 7) ∧
      ((v % 30 = 5 ∨ v % 30 = 11) → B₁' % 5 = 0) ∧
      (v % 30 = 23 → B₂' % 30 = 11 ∨ B₂' % 30 = 21) ∧
      ((v % 90 = 29 ∨ v % 90 = 47 ∨ v % 90 = 59 ∨ v % 90 = 77) → B₂' % 30 = 9) ∧
      ((v % 90 = 17 ∨ v % 90 = 89) → B₂' % 30 = 29) := by
  decide +kernel

private lemma three_div_mod360_props {B : ℕ} (hmod6 : B % 6 = 5) :
    let B₁ := B * ((B + 4) / 3)
    let B₂ := B₁ * ((B₁ + 5) / 4)
    B₁ % 8 = 7 ∧
      ((B % 30 = 5 ∨ B % 30 = 11) → 5 ∣ B₁) ∧
      (B % 30 = 23 → B₂ % 30 = 11 ∨ B₂ % 30 = 21) ∧
      ((B % 90 = 29 ∨ B % 90 = 47 ∨ B % 90 = 59 ∨ B % 90 = 77) → B₂ % 30 = 9) ∧
      ((B % 90 = 17 ∨ B % 90 = 89) → B₂ % 30 = 29) := by
  dsimp only
  obtain ⟨hinv8, hinv30, hinvB₂⟩ := three_div_mod360_invariance hmod6
  have htab := three_div_fin360_table ⟨B % 360, Nat.mod_lt B (by decide)⟩
  dsimp only at hinv8 hinv30 hinvB₂ htab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hinv8]
    exact htab.1 (by omega)
  · intro h30
    have hY5 : ((B % 360) * ((B % 360 + 4) / 3)) % 5 = 0 := htab.2.1 (by omega)
    have h1 : (B * ((B + 4) / 3)) % 5 = ((B * ((B + 4) / 3)) % 30) % 5 := by omega
    have h2 : (((B % 360) * ((B % 360 + 4) / 3)) % 30) % 5 =
        ((B % 360) * ((B % 360 + 4) / 3)) % 5 := by omega
    have hX5 : (B * ((B + 4) / 3)) % 5 = 0 := by rw [h1, hinv30, h2, hY5]
    exact Nat.dvd_of_mod_eq_zero hX5
  · intro h23
    rw [hinvB₂]
    exact htab.2.2.1 (by omega)
  · intro h90
    rw [hinvB₂]
    exact htab.2.2.2.1 (by omega)
  · intro h90
    rw [hinvB₂]
    exact htab.2.2.2.2 (by omega)

/-- Exact 3-step `3 / B` across all `7 / 10` (`70%`) sharp 3-step reduced residue classes
`B % 6 = 1 ∨ B % 30 = 5 ∨ B % 30 = 11`, from any `OddAbove L A`. -/
lemma three_div_sharp_three_step_above {L B : ℕ} {A : Set ℕ}
    (hA : OddAbove L A) (hB_odd : Odd B) (hB5 : 5 ≤ B) (hLB : 3 * L ≤ B)
    (hmod : B % 6 = 1 ∨ B % 30 = 5 ∨ B % 30 = 11) :
    greedyUnitFractionRem A ((3 : ℚ) / B) 0 ≠ 0 ∧
      greedyUnitFractionRem A ((3 : ℚ) / B) 1 ≠ 0 ∧
      ∀ t ≥ 2, greedyUnitFractionRem A ((3 : ℚ) / B) t = 0 := by
  rcases hmod with h6 | h30
  · exact three_div_one_mod_six_above hA hB_odd hB5 hLB h6
  · have hmod6 : B % 6 = 5 := by omega
    obtain ⟨hB₁_8, h5_prop, _, _, _⟩ := three_div_mod360_props hmod6
    have h5_B₁ : 5 ∣ B * ((B + 4) / 3) := h5_prop h30
    generalize hd₁_def : (B + 4) / 3 = d₁ at hB₁_8 h5_B₁
    have h3d₁ : 3 * d₁ = B + 4 := by subst hd₁_def; omega
    clear hd₁_def
    have hd₁_odd : Odd d₁ := by rw [Nat.odd_iff]; omega
    have hd₁_3 : 3 ≤ d₁ := by omega
    let B₁ := B * d₁
    have hB₁_pos : 0 < B₁ := Nat.mul_pos (by omega) (by omega)
    have hB₁_odd : Odd B₁ := hB_odd.mul hd₁_odd
    have heq : (3 * d₁ - B) * B₁ = 4 * (B * d₁) := by
      rw [show 3 * d₁ - B = 4 by omega]
    obtain ⟨hA₁, _, hne0, hstep⟩ :=
      greedy_step_above (a := 3) (b := B) (d := d₁) (a' := 4) (b' := B₁)
        hA (by decide) (by omega) hd₁_odd (by omega)
        (by omega) (by omega) (by decide) hB₁_pos heq
    push_cast at hne0 hstep
    have h7_le_B₁ : 7 ≤ B₁ := by
      calc 7 ≤ 5 * 3 := by decide
        _ ≤ B * d₁ := Nat.mul_le_mul hB5 hd₁_3
    have h4d₁_le_B₁ : 4 * d₁ ≤ B₁ := Nat.mul_le_mul_right d₁ (by omega : 4 ≤ B)
    obtain ⟨hne1, hzero⟩ :=
      four_div_seven_five_dvd_above hA₁ hB₁_odd h7_le_B₁ h4d₁_le_B₁ hB₁_8
        (dvd_mul_of_dvd_left h5_B₁ _)
    refine ⟨hne0, by rw [hstep 0]; exact hne1, fun t ht => ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [hstep u]
    exact hzero u (by omega)

/-- Exact 5-step `3 / B` across all `53 / 210` 5-step reduced residue classes mod `630`,
from any `OddAbove L A`. -/
lemma three_div_exact_five_step_above {L B : ℕ} {A : Set ℕ}
    (hA : OddAbove L A) (hB_odd : Odd B) (hB5 : 5 ≤ B) (hLB : 3 * L ≤ B)
    (hmod :
      B % 30 = 23 ∨
      (B % 90 = 29 ∨ B % 90 = 47 ∨ B % 90 = 59 ∨ B % 90 = 77) ∨
      (B % 630 = 17 ∨ B % 630 = 269 ∨ B % 630 = 287 ∨ B % 630 = 539)) :
    greedyUnitFractionRem A ((3 : ℚ) / B) 0 ≠ 0 ∧
      greedyUnitFractionRem A ((3 : ℚ) / B) 1 ≠ 0 ∧
      greedyUnitFractionRem A ((3 : ℚ) / B) 2 ≠ 0 ∧
      greedyUnitFractionRem A ((3 : ℚ) / B) 3 ≠ 0 ∧
      ∀ t ≥ 4, greedyUnitFractionRem A ((3 : ℚ) / B) t = 0 := by
  have hmod6 : B % 6 = 5 := by omega
  obtain ⟨hB₁_8, _, h23_prop, h90_prop, h17_prop⟩ := three_div_mod360_props hmod6
  have hB₂_branch :
      let B₁ := B * ((B + 4) / 3)
      let B₂ := B₁ * ((B₁ + 5) / 4)
      (B₂ % 30 = 11 ∨ B₂ % 30 = 21) ∨ B₂ % 30 = 9 ∨ (B₂ % 30 = 29 ∧ 7 ∣ B₂) := by
    dsimp only
    rcases hmod with h23 | h90 | h630
    · exact Or.inl (h23_prop h23)
    · exact Or.inr (Or.inl (h90_prop h90))
    · right; right
      have h29 := h17_prop (by omega)
      have h7_B₁ : 7 ∣ B * ((B + 4) / 3) := by
        rcases h630 with h17 | h269 | h287 | h539
        · have h7d₁ : 7 ∣ (B + 4) / 3 := ⟨((B + 4) / 3) / 7, by omega⟩
          exact dvd_mul_of_dvd_right h7d₁ B
        · have h7d₁ : 7 ∣ (B + 4) / 3 := ⟨((B + 4) / 3) / 7, by omega⟩
          exact dvd_mul_of_dvd_right h7d₁ B
        · have h7B : 7 ∣ B := ⟨B / 7, by omega⟩
          exact dvd_mul_of_dvd_left h7B _
        · have h7B : 7 ∣ B := ⟨B / 7, by omega⟩
          exact dvd_mul_of_dvd_left h7B _
      exact ⟨h29, dvd_mul_of_dvd_left h7_B₁ _⟩
  dsimp only at hB₂_branch
  generalize hd₁_def : (B + 4) / 3 = d₁ at hB₁_8 hB₂_branch
  have h3d₁ : 3 * d₁ = B + 4 := by subst hd₁_def; omega
  clear hd₁_def
  have hd₁_odd : Odd d₁ := by rw [Nat.odd_iff]; omega
  have hd₁_3 : 3 ≤ d₁ := by omega
  let B₁ := B * d₁
  have hB₁_pos : 0 < B₁ := Nat.mul_pos (by omega) (by omega)
  have hB₁_odd : Odd B₁ := hB_odd.mul hd₁_odd
  have heq : (3 * d₁ - B) * B₁ = 4 * (B * d₁) := by
    rw [show 3 * d₁ - B = 4 by omega]
  obtain ⟨hA₁, _, hne0, hstep⟩ :=
    greedy_step_above (a := 3) (b := B) (d := d₁) (a' := 4) (b' := B₁)
      hA (by decide) (by omega) hd₁_odd (by omega)
      (by omega) (by omega) (by decide) hB₁_pos heq
  push_cast at hne0 hstep
  have h7_le_B₁ : 7 ≤ B₁ := by
    calc 7 ≤ 5 * 3 := by decide
      _ ≤ B * d₁ := Nat.mul_le_mul hB5 hd₁_3
  have h4d₁_le_B₁ : 4 * d₁ ≤ B₁ := Nat.mul_le_mul_right d₁ (by omega : 4 ≤ B)
  obtain ⟨hne1, hne2, hne3, hzero⟩ :=
    four_div_seven_four_step_above hA₁ hB₁_odd h7_le_B₁ h4d₁_le_B₁ hB₁_8 hB₂_branch
  refine ⟨hne0, by rw [hstep 0]; exact hne1, by rw [hstep 1]; exact hne2,
    by rw [hstep 2]; exact hne3, fun t ht => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [hstep u]
  exact hzero u (by omega)

/- ## Section 5. Named Upstream Arithmetic Slice Theorems & Exact Density Predicates -/

/-- Exact residue predicate covering `200 / 210 = 20 / 21` (`95.238%`) of reduced odd `b > 3`
for `3 / b`. -/
def ThreeDivReducedCovered (b : ℕ) : Prop :=
  b % 6 = 1 ∨ b % 30 = 5 ∨ b % 30 = 11 ∨ b % 30 = 23 ∨
    b % 90 = 29 ∨ b % 90 = 47 ∨ b % 90 = 59 ∨ b % 90 = 77 ∨
    b % 630 = 17 ∨ b % 630 = 269 ∨ b % 630 = 287 ∨ b % 630 = 539

instance (b : ℕ) : Decidable (ThreeDivReducedCovered b) := by
  unfold ThreeDivReducedCovered; infer_instance

/-- Exact residue predicate covering `305 / 315 = 61 / 63` (`96.825%`) of all odd `b > 3`
for `3 / b`. -/
def ThreeDivOddCovered (b : ℕ) : Prop :=
  b % 3 = 0 ∨ ThreeDivReducedCovered b

instance (b : ℕ) : Decidable (ThreeDivOddCovered b) := by
  unfold ThreeDivOddCovered; infer_instance

/-- Exact residue predicate covering `600 / 630 = 20 / 21` (`95.238%`) of all odd `b ≥ 3`
for `2 / b`. -/
def TwoDivOddCovered (b : ℕ) : Prop :=
  b % 12 = 1 ∨ b % 12 = 3 ∨ b % 12 = 5 ∨ b % 12 = 9 ∨
    ((b % 12 = 7 ∨ b % 12 = 11) ∧ ThreeDivReducedCovered (b * ((b + 3) / 2)))

instance (b : ℕ) : Decidable (TwoDivOddCovered b) := by
  unfold TwoDivOddCovered; infer_instance

/-- Exact residue predicate covering `320 / 420 = 16 / 21` (`76.190%`) of all odd `b ≥ 5`
for `4 / b` in at most 4 steps. -/
def FourDivFourStepCovered (b : ℕ) : Prop :=
  b % 8 = 1 ∨ b % 8 = 3 ∨ b % 40 = 7 ∨ b % 40 = 15 ∨ b % 40 = 23 ∨ b % 56 = 21 ∨
    b % 120 = 31 ∨ b % 120 = 39 ∨ b % 120 = 79 ∨ b % 120 = 111 ∨
    b % 840 = 119 ∨ b % 840 = 191 ∨ b % 840 = 359 ∨ b % 840 = 791

instance (b : ℕ) : Decidable (FourDivFourStepCovered b) := by
  unfold FourDivFourStepCovered; infer_instance

/-- Combined `OddAbove L A` termination for `3 / B` across all `200 / 210` covered reduced
classes mod `630`. -/
lemma three_div_reduced_covered_above {L B : ℕ} {A : Set ℕ}
    (hA : OddAbove L A) (hB_odd : Odd B) (hB5 : 5 ≤ B) (hLB : 3 * L ≤ B)
    (hcov : ThreeDivReducedCovered B) :
    ∀ t ≥ 4, greedyUnitFractionRem A ((3 : ℚ) / B) t = 0 := by
  unfold ThreeDivReducedCovered at hcov
  have hsplit : (B % 6 = 1 ∨ B % 30 = 5 ∨ B % 30 = 11) ∨
      (B % 30 = 23 ∨ (B % 90 = 29 ∨ B % 90 = 47 ∨ B % 90 = 59 ∨ B % 90 = 77) ∨
       (B % 630 = 17 ∨ B % 630 = 269 ∨ B % 630 = 287 ∨ B % 630 = 539)) := by
    tauto
  rcases hsplit with h3 | h5
  · obtain ⟨_, _, hzero⟩ := three_div_sharp_three_step_above hA hB_odd hB5 hLB h3
    exact fun t ht => hzero t (by omega)
  · exact (three_div_exact_five_step_above hA hB_odd hB5 hLB h5).2.2.2.2

/-- **Unconditional `3 / (6 * k + 1)` Sharp 3-Step Theorem (`1 / 2` of reduced odd `b`)**:
Covers `3 / (12 * m + 1)` and `3 / (12 * m + 7)` simultaneously. -/
theorem erdos_282_three_div_one_mod_six {k : ℕ} (hk : 1 ≤ k) :
    greedyUnitFractionRem { n | Odd n } ((3 : ℚ) / (6 * k + 1 : ℕ)) 0 ≠ 0 ∧
      greedyUnitFractionRem { n | Odd n } ((3 : ℚ) / (6 * k + 1 : ℕ)) 1 ≠ 0 ∧
      (∀ t ≥ 2, greedyUnitFractionRem { n | Odd n } ((3 : ℚ) / (6 * k + 1 : ℕ)) t = 0) ∧
      greedyUnitFractionRem { n | Odd n } ((3 : ℚ) / (6 * k + 1 : ℕ)) =ᶠ[atTop] 0 := by
  obtain ⟨h0, h1, hall⟩ :=
    three_div_one_mod_six_above (B := 6 * k + 1)
      oddAbove_zero ⟨3 * k, by ring⟩ (by omega) (by omega) (by omega)
  exact ⟨h0, h1, hall, eventually_atTop.mpr ⟨2, hall⟩⟩

/-- **Unconditional `3 / (12 * m + 1)` Sharp 3-Step Corollary**. -/
theorem erdos_282_three_div_one_mod_twelve {m : ℕ} (hm : 1 ≤ m) :
    greedyUnitFractionRem { n | Odd n } ((3 : ℚ) / (12 * m + 1 : ℕ)) =ᶠ[atTop] 0 := by
  rw [show 12 * m + 1 = 6 * (2 * m) + 1 by ring]
  exact (erdos_282_three_div_one_mod_six (k := 2 * m) (by omega)).2.2.2

/-- **Unconditional `3 / b` Sharp 3-Step Master Slice (`7 / 10 = 70%` of reduced odd `b > 3`)**:
Every odd `b ≥ 5` with `b % 6 = 1 ∨ b % 30 = 5 ∨ b % 30 = 11` terminates in exact 3 steps. -/
theorem erdos_282_three_div_sharp_three_step {b : ℕ} (hb_odd : Odd b) (hb5 : 5 ≤ b)
    (hmod : b % 6 = 1 ∨ b % 30 = 5 ∨ b % 30 = 11) :
    ((3 : ℚ) / b) ∈ Set.Ioo 0 1 ∧
      greedyUnitFractionRem { n | Odd n } ((3 : ℚ) / b) 0 ≠ 0 ∧
      greedyUnitFractionRem { n | Odd n } ((3 : ℚ) / b) 1 ≠ 0 ∧
      (∀ t ≥ 2, greedyUnitFractionRem { n | Odd n } ((3 : ℚ) / b) t = 0) ∧
      greedyUnitFractionRem { n | Odd n } ((3 : ℚ) / b) =ᶠ[atTop] 0 := by
  have hx : ((3 : ℚ) / b) ∈ Set.Ioo 0 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    exact_mod_cast (show 3 < b by omega)
  obtain ⟨h0, h1, hall⟩ :=
    three_div_sharp_three_step_above oddAbove_zero hb_odd hb5 (by omega) hmod
  exact ⟨hx, h0, h1, hall, eventually_atTop.mpr ⟨2, hall⟩⟩

/-- **Unconditional `3 / b` Reduced Master Slice (`200 / 210 = 20 / 21 ≈ 95.238%`)**:
Every odd `b > 3` (`5 ≤ b`) satisfying `ThreeDivReducedCovered b` terminates in at most 5 steps. -/
theorem erdos_282_three_div_reduced_slice {b : ℕ} (hb_odd : Odd b) (hb5 : 5 ≤ b)
    (hcov : ThreeDivReducedCovered b) :
    ((3 : ℚ) / b) ∈ Set.Ioo 0 1 ∧
      (∀ t ≥ 4, greedyUnitFractionRem { n | Odd n } ((3 : ℚ) / b) t = 0) ∧
      greedyUnitFractionRem { n | Odd n } ((3 : ℚ) / b) =ᶠ[atTop] 0 := by
  have hx : ((3 : ℚ) / b) ∈ Set.Ioo 0 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    exact_mod_cast (show 3 < b by omega)
  have hall := three_div_reduced_covered_above oddAbove_zero hb_odd hb5 (by omega) hcov
  exact ⟨hx, hall, eventually_atTop.mpr ⟨4, hall⟩⟩

/-- **Unconditional `3 / b` Full Odd Slice (`305 / 315 = 61 / 63 ≈ 96.825%` of all odd `b > 3`)**:
Includes `3 ∣ b` (`3 / (3 * m) = 1 / m`, 1 step) together with `ThreeDivReducedCovered b`. -/
theorem erdos_282_three_div_odd_slice {b : ℕ} (hb_odd : Odd b) (hb_gt3 : 3 < b)
    (hcov : ThreeDivOddCovered b) :
    ((3 : ℚ) / b) ∈ Set.Ioo 0 1 ∧
      greedyUnitFractionRem { n | Odd n } ((3 : ℚ) / b) =ᶠ[atTop] 0 := by
  have hb5 : 5 ≤ b := by
    have := Nat.odd_iff.mp hb_odd
    omega
  rcases hcov with hdiv3 | hred
  · let m := b / 3
    have hbm : b = 3 * m := by dsimp [m]; omega
    have hm_odd : Odd m := hb_odd.of_dvd_nat ⟨3, by rw [hbm, mul_comm]⟩
    have hm_gt1 : 1 < m := by omega
    have hq : ((3 : ℚ) / b) = 1 / (m : ℚ) := by
      rw [hbm]
      push_cast
      have hm_ne : (m : ℚ) ≠ 0 := by positivity
      field_simp [hm_ne]
    rw [hq]
    exact erdos_282_unit_odd hm_odd hm_gt1
  · obtain ⟨hx, _, hev⟩ := erdos_282_three_div_reduced_slice hb_odd hb5 hred
    exact ⟨hx, hev⟩

/-- Exact 4-step termination for `2 / 3 = 1 / 3 + 1 / 5 + 1 / 9 + 1 / 45`. -/
theorem erdos_282_two_thirds :
    greedyUnitFractionRem { n | Odd n } ((2 : ℚ) / 3) 0 ≠ 0 ∧
      greedyUnitFractionRem { n | Odd n } ((2 : ℚ) / 3) 1 ≠ 0 ∧
      greedyUnitFractionRem { n | Odd n } ((2 : ℚ) / 3) 2 ≠ 0 ∧
      (∀ t ≥ 3, greedyUnitFractionRem { n | Odd n } ((2 : ℚ) / 3) t = 0) ∧
      greedyUnitFractionRem { n | Odd n } ((2 : ℚ) / 3) =ᶠ[atTop] 0 := by
  let A₀ : Set ℕ := { n | Odd n }
  let S₀ : Set ℕ := { n | n ∈ A₀ ∧ 1 / ((2 : ℚ) / 3) ≤ (n : ℚ) }
  have h3S₀ : 3 ∈ S₀ := ⟨⟨1, rfl⟩, by norm_num⟩
  have hsInf₀ : sInf S₀ = 3 := by
    apply le_antisymm (Nat.sInf_le h3S₀)
    obtain ⟨hm_odd, hm_ge⟩ := Nat.sInf_mem ⟨3, h3S₀⟩
    have hmul : (3 : ℚ) ≤ 2 * ((sInf S₀ : ℕ) : ℚ) := by linarith
    have hmul_nat : 3 ≤ 2 * sInf S₀ := by exact_mod_cast hmul
    have := Nat.odd_iff.mp hm_odd
    omega
  have hstep₀_0 : greedyUnitFractionRem A₀ ((2 : ℚ) / 3) 0 = (1 : ℚ) / 3 := by
    conv_lhs => unfold greedyUnitFractionRem
    rw [if_neg (by norm_num)]
    change (2 : ℚ) / 3 - 1 / ((sInf S₀ : ℕ) : ℚ) = (1 : ℚ) / 3
    rw [hsInf₀]
    norm_num
  have hstep₀_succ : ∀ t, greedyUnitFractionRem A₀ ((2 : ℚ) / 3) (t + 1) =
      greedyUnitFractionRem (A₀ \ {3}) ((1 : ℚ) / 3) t := by
    intro t
    conv_lhs => unfold greedyUnitFractionRem
    rw [if_neg (by norm_num)]
    change greedyUnitFractionRem (A₀ \ {sInf S₀}) ((2 : ℚ) / 3 - 1 / ((sInf S₀ : ℕ) : ℚ)) t = _
    rw [hsInf₀]
    congr 1
    norm_num
  let A₁ : Set ℕ := A₀ \ {3}
  let S₁ : Set ℕ := { n | n ∈ A₁ ∧ 1 / ((1 : ℚ) / 3) ≤ (n : ℚ) }
  have h5S₁ : 5 ∈ S₁ := ⟨⟨⟨2, rfl⟩, by simp⟩, by norm_num⟩
  have hsInf₁ : sInf S₁ = 5 := by
    apply le_antisymm (Nat.sInf_le h5S₁)
    obtain ⟨⟨hm_odd, hm_ne3⟩, hm_ge⟩ := Nat.sInf_mem ⟨5, h5S₁⟩
    simp only [mem_singleton_iff] at hm_ne3
    rw [one_div_one_div] at hm_ge
    have h3 : 3 ≤ sInf S₁ := by exact_mod_cast hm_ge
    have := Nat.odd_iff.mp hm_odd
    omega
  have hstep₁_0 : greedyUnitFractionRem A₁ ((1 : ℚ) / 3) 0 = (2 : ℚ) / 15 := by
    conv_lhs => unfold greedyUnitFractionRem
    rw [if_neg (by norm_num)]
    change (1 : ℚ) / 3 - 1 / ((sInf S₁ : ℕ) : ℚ) = (2 : ℚ) / 15
    rw [hsInf₁]
    norm_num
  have hstep₁_succ : ∀ t, greedyUnitFractionRem A₁ ((1 : ℚ) / 3) (t + 1) =
      greedyUnitFractionRem (A₁ \ {5}) ((2 : ℚ) / 15) t := by
    intro t
    conv_lhs => unfold greedyUnitFractionRem
    rw [if_neg (by norm_num)]
    change greedyUnitFractionRem (A₁ \ {sInf S₁}) ((1 : ℚ) / 3 - 1 / ((sInf S₁ : ℕ) : ℚ)) t = _
    rw [hsInf₁]
    congr 1
    norm_num
  have hA₂ : OddAbove 5 (A₁ \ {5}) := by
    refine ⟨fun n hn => hn.1.1, fun n ho hgt => ⟨⟨ho, ?_⟩, ?_⟩⟩
    · simp only [mem_singleton_iff]; omega
    · simp only [mem_singleton_iff]; omega
  obtain ⟨hne2, hzero⟩ :=
    two_div_two_step_above (B := 15) hA₂ (show Odd 15 from ⟨7, rfl⟩) (by decide) (by decide)
      (Or.inr (Or.inl rfl))
  push_cast at hne2 hzero
  have hall : ∀ t ≥ 3, greedyUnitFractionRem A₀ ((2 : ℚ) / 3) t = 0 := by
    intro t ht
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
    rw [show u + 2 = (u + 1) + 1 by omega, hstep₀_succ (u + 1), hstep₁_succ u]
    exact hzero u (by omega)
  refine ⟨by rw [hstep₀_0]; norm_num, by rw [hstep₀_succ 0, hstep₁_0]; norm_num,
    by rw [hstep₀_succ 1, hstep₁_succ 0]; exact hne2, hall, eventually_atTop.mpr ⟨3, hall⟩⟩

/-- **Unconditional `2 / b` Exact 4-Step Slice (`84 / 630 = 2 / 15` of all odd `b`)**:
Every `b` with `b % 60 ∈ {7, 35, 47, 55}` terminates in exact 4 steps. -/
theorem erdos_282_two_div_four_step_mod_sixty {b : ℕ}
    (hmod : b % 60 = 7 ∨ b % 60 = 35 ∨ b % 60 = 47 ∨ b % 60 = 55) :
    ((2 : ℚ) / b) ∈ Set.Ioo 0 1 ∧
      greedyUnitFractionRem { n | Odd n } ((2 : ℚ) / b) 0 ≠ 0 ∧
      greedyUnitFractionRem { n | Odd n } ((2 : ℚ) / b) 1 ≠ 0 ∧
      greedyUnitFractionRem { n | Odd n } ((2 : ℚ) / b) 2 ≠ 0 ∧
      (∀ t ≥ 3, greedyUnitFractionRem { n | Odd n } ((2 : ℚ) / b) t = 0) ∧
      greedyUnitFractionRem { n | Odd n } ((2 : ℚ) / b) =ᶠ[atTop] 0 := by
  have hb7 : 7 ≤ b := by omega
  have hb_odd : Odd b := by rw [Nat.odd_iff]; omega
  obtain ⟨d₁, h2d₁⟩ : ∃ d₁, 2 * d₁ = b + 3 := ⟨(b + 3) / 2, by omega⟩
  have hd₁_odd : Odd d₁ := by rw [Nat.odd_iff]; omega
  let B₁ := b * d₁
  have hB₁_pos : 0 < B₁ := Nat.mul_pos (by omega) (by omega)
  have hB₁_odd : Odd B₁ := hb_odd.mul hd₁_odd
  have heq : (2 * d₁ - b) * B₁ = 3 * (b * d₁) := by
    rw [show 2 * d₁ - b = 3 by omega]
  obtain ⟨hA₁, _, hne0, hstep⟩ :=
    greedy_step_above (a := 2) (b := b) (d := d₁) (a' := 3) (b' := B₁)
      oddAbove_zero (by decide) (by omega) hd₁_odd (by omega)
      (by omega) (by omega) (by decide) hB₁_pos heq
  push_cast at hne0 hstep
  have hB₁_sharp : B₁ % 6 = 1 ∨ B₁ % 30 = 5 ∨ B₁ % 30 = 11 := by
    let q := b / 60
    have hcases : (b = 60 * q + 7 ∧ d₁ = 30 * q + 5) ∨
        (b = 60 * q + 35 ∧ d₁ = 30 * q + 19) ∨
        (b = 60 * q + 47 ∧ d₁ = 30 * q + 25) ∨
        (b = 60 * q + 55 ∧ d₁ = 30 * q + 29) := by
      dsimp [q]; omega
    rcases hcases with ⟨hbq, hdq⟩ | ⟨hbq, hdq⟩ | ⟨hbq, hdq⟩ | ⟨hbq, hdq⟩
    · right; left
      have : B₁ = 30 * (60 * q * q + 17 * q + 1) + 5 := by dsimp [B₁]; rw [hbq, hdq]; ring
      omega
    · right; left
      have : B₁ = 30 * (60 * q * q + 73 * q + 22) + 5 := by dsimp [B₁]; rw [hbq, hdq]; ring
      omega
    · right; left
      have : B₁ = 30 * (60 * q * q + 97 * q + 39) + 5 := by dsimp [B₁]; rw [hbq, hdq]; ring
      omega
    · right; left
      have : B₁ = 30 * (60 * q * q + 113 * q + 53) + 5 := by dsimp [B₁]; rw [hbq, hdq]; ring
      omega
  have h5_le_B₁ : 5 ≤ B₁ := by
    have hd₁_5 : 5 ≤ d₁ := by omega
    calc 5 ≤ 7 * 5 := by decide
      _ ≤ b * d₁ := Nat.mul_le_mul hb7 hd₁_5
  have h3d₁_le_B₁ : 3 * d₁ ≤ B₁ := Nat.mul_le_mul_right d₁ (by omega : 3 ≤ b)
  obtain ⟨hne1, hne2, hzero⟩ :=
    three_div_sharp_three_step_above hA₁ hB₁_odd h5_le_B₁ h3d₁_le_B₁ hB₁_sharp
  have hx : ((2 : ℚ) / b) ∈ Set.Ioo 0 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    exact_mod_cast (show 2 < b by omega)
  have hall : ∀ t ≥ 3, greedyUnitFractionRem { n | Odd n } ((2 : ℚ) / b) t = 0 := by
    intro t ht
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [hstep u]
    exact hzero u (by omega)
  exact ⟨hx, hne0, by rw [hstep 0]; exact hne1, by rw [hstep 1]; exact hne2,
    hall, eventually_atTop.mpr ⟨3, hall⟩⟩

/-- **Unconditional `2 / b` Master Odd Slice (`600 / 630 = 20 / 21 ≈ 95.238%` of all odd `b ≥ 3`)**:
Every odd `b ≥ 3` satisfying `TwoDivOddCovered b` terminates in at most 6 steps (`t ≥ 5`). -/
theorem erdos_282_two_div_odd_slice {b : ℕ} (hb_odd : Odd b) (hb3 : 3 ≤ b)
    (hcov : TwoDivOddCovered b) :
    ((2 : ℚ) / b) ∈ Set.Ioo 0 1 ∧
      (∀ t ≥ 5, greedyUnitFractionRem { n | Odd n } ((2 : ℚ) / b) t = 0) ∧
      greedyUnitFractionRem { n | Odd n } ((2 : ℚ) / b) =ᶠ[atTop] 0 := by
  have hx : ((2 : ℚ) / b) ∈ Set.Ioo 0 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    exact_mod_cast (show 2 < b by omega)
  by_cases hb_eq3 : b = 3
  · subst hb_eq3
    obtain ⟨_, _, _, hall3, hev3⟩ := erdos_282_two_thirds
    exact ⟨hx, fun t ht => hall3 t (by omega), hev3⟩
  · have hb5 : 5 ≤ b := by
      have := Nat.odd_iff.mp hb_odd
      omega
    unfold TwoDivOddCovered at hcov
    have hsplit : (b % 12 = 1 ∨ b % 12 = 3 ∨ b % 12 = 5 ∨ b % 12 = 9) ∨
        ((b % 12 = 7 ∨ b % 12 = 11) ∧ ThreeDivReducedCovered (b * ((b + 3) / 2))) := by
      tauto
    rcases hsplit with h2 | ⟨h7_11, hred⟩
    · obtain ⟨_, hzero⟩ :=
        two_div_two_step_above oddAbove_zero hb_odd (by omega) (by omega) h2
      have hall : ∀ t ≥ 5, greedyUnitFractionRem { n | Odd n } ((2 : ℚ) / b) t = 0 :=
        fun t ht => hzero t (by omega)
      exact ⟨hx, hall, eventually_atTop.mpr ⟨5, hall⟩⟩
    · generalize hd₁_def : (b + 3) / 2 = d₁ at hred
      have h2d₁ : 2 * d₁ = b + 3 := by subst hd₁_def; omega
      clear hd₁_def
      have hd₁_odd : Odd d₁ := by rw [Nat.odd_iff]; omega
      let B₁ := b * d₁
      have hB₁_pos : 0 < B₁ := Nat.mul_pos (by omega) (by omega)
      have hB₁_odd : Odd B₁ := hb_odd.mul hd₁_odd
      have heq : (2 * d₁ - b) * B₁ = 3 * (b * d₁) := by
        rw [show 2 * d₁ - b = 3 by omega]
      obtain ⟨hA₁, _, _, hstep⟩ :=
        greedy_step_above (a := 2) (b := b) (d := d₁) (a' := 3) (b' := B₁)
          oddAbove_zero (by decide) (by omega) hd₁_odd (by omega)
          (by omega) (by omega) (by decide) hB₁_pos heq
      push_cast at hstep
      have h5_le_B₁ : 5 ≤ B₁ := by
        calc 5 ≤ 5 * 1 := by decide
          _ ≤ b * d₁ := Nat.mul_le_mul hb5 (by omega)
      have h3d₁_le_B₁ : 3 * d₁ ≤ B₁ := Nat.mul_le_mul_right d₁ (by omega : 3 ≤ b)
      have hzero₁ := three_div_reduced_covered_above hA₁ hB₁_odd h5_le_B₁ h3d₁_le_B₁ hred
      have hall : ∀ t ≥ 5, greedyUnitFractionRem { n | Odd n } ((2 : ℚ) / b) t = 0 := by
        intro t ht
        obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
        rw [hstep u]
        exact hzero₁ u (by omega)
      exact ⟨hx, hall, eventually_atTop.mpr ⟨5, hall⟩⟩

private lemma four_div_mod120_invariance {B : ℕ} (hmod8 : B % 8 = 7) :
    (B * ((B + 5) / 4)) % 30 = ((B % 120) * ((B % 120 + 5) / 4)) % 30 := by
  let r := B % 120
  have hd : (B + 5) / 4 = 30 * (B / 120) + (r + 5) / 4 := by dsimp [r]; omega
  have hd30 : ((B + 5) / 4) % 30 = ((r + 5) / 4) % 30 := by rw [hd]; omega
  have hB30 : B % 30 = r % 30 := by dsimp [r]; omega
  rw [Nat.mul_mod, hB30, hd30, ← Nat.mul_mod]

private lemma four_div_fin120_table :
    ∀ r : Fin 120,
      let v := r.val
      let B₁' := v * ((v + 5) / 4)
      (v % 40 = 15 → B₁' % 5 = 0) ∧
      ((v % 40 = 7 ∨ v % 40 = 23) → B₁' % 30 = 11 ∨ B₁' % 30 = 21) ∧
      ((v % 120 = 31 ∨ v % 120 = 39 ∨ v % 120 = 79 ∨ v % 120 = 111) → B₁' % 30 = 9) ∧
      ((v % 120 = 71 ∨ v % 120 = 119) → B₁' % 30 = 29) := by
  decide +kernel

private lemma four_div_mod120_props {b : ℕ} (hmod8 : b % 8 = 7) :
    let B₁ := b * ((b + 5) / 4)
    (b % 40 = 15 → 5 ∣ B₁) ∧
      ((b % 40 = 7 ∨ b % 40 = 23) → B₁ % 30 = 11 ∨ B₁ % 30 = 21) ∧
      ((b % 120 = 31 ∨ b % 120 = 39 ∨ b % 120 = 79 ∨ b % 120 = 111) → B₁ % 30 = 9) ∧
      ((b % 120 = 71 ∨ b % 120 = 119) → B₁ % 30 = 29) := by
  dsimp only
  have hinv := four_div_mod120_invariance hmod8
  have htab := four_div_fin120_table ⟨b % 120, Nat.mod_lt b (by decide)⟩
  dsimp only at htab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h15
    have hY5 : ((b % 120) * ((b % 120 + 5) / 4)) % 5 = 0 := htab.1 (by omega)
    have h1 : (b * ((b + 5) / 4)) % 5 = ((b * ((b + 5) / 4)) % 30) % 5 := by omega
    have h2 : (((b % 120) * ((b % 120 + 5) / 4)) % 30) % 5 =
        ((b % 120) * ((b % 120 + 5) / 4)) % 5 := by omega
    have hX5 : (b * ((b + 5) / 4)) % 5 = 0 := by rw [h1, hinv, h2, hY5]
    exact Nat.dvd_of_mod_eq_zero hX5
  · intro h7_23
    rw [hinv]
    exact htab.2.1 (by omega)
  · intro h120
    rw [hinv]
    exact htab.2.2.1 (by omega)
  · intro h120
    rw [hinv]
    exact htab.2.2.2 (by omega)

/-- **Unconditional `4 / b` Master 4-Step Slice (`320 / 420 = 16 / 21 ≈ 76.190%` of odd `b ≥ 5`)**:
Every odd `b ≥ 5` satisfying `FourDivFourStepCovered b` terminates in at most 4 steps (`t ≥ 3`). -/
theorem erdos_282_four_div_four_step_slice {b : ℕ} (hb_odd : Odd b) (hb5 : 5 ≤ b)
    (hcov : FourDivFourStepCovered b) :
    ((4 : ℚ) / b) ∈ Set.Ioo 0 1 ∧
      (∀ t ≥ 3, greedyUnitFractionRem { n | Odd n } ((4 : ℚ) / b) t = 0) ∧
      greedyUnitFractionRem { n | Odd n } ((4 : ℚ) / b) =ᶠ[atTop] 0 := by
  have hx : ((4 : ℚ) / b) ∈ Set.Ioo 0 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    exact_mod_cast (show 4 < b by omega)
  unfold FourDivFourStepCovered at hcov
  have hb7 : 7 ≤ b := by
    have := Nat.odd_iff.mp hb_odd
    omega
  have hsplit : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 56 = 21 ∨ b % 40 = 15 ∨
      ((b % 40 = 7 ∨ b % 40 = 23) ∨
       (b % 120 = 31 ∨ b % 120 = 39 ∨ b % 120 = 79 ∨ b % 120 = 111) ∨
       (b % 840 = 119 ∨ b % 840 = 191 ∨ b % 840 = 359 ∨ b % 840 = 791)) := by
    tauto
  have hall : ∀ t ≥ 3, greedyUnitFractionRem { n | Odd n } ((4 : ℚ) / b) t = 0 := by
    rcases hsplit with h1 | h3 | h56 | h15 | h4step
    · exact four_div_one_mod_eight_above oddAbove_zero hb_odd (by omega) (by omega) h1
    · obtain ⟨d, h4d⟩ : ∃ d, 4 * d = b + 1 := ⟨(b + 1) / 4, by omega⟩
      have hd_odd : Odd d := by rw [Nat.odd_iff]; omega
      have hdvd : (4 * d - b) ∣ b * d := by
        rw [show 4 * d - b = 1 by omega]
        exact one_dvd _
      obtain ⟨_, hzero⟩ :=
        greedy_two_step_above (a := 4) (b := b) (d₁ := d)
          oddAbove_zero (by decide) hb_odd hd_odd
          (by omega) (by omega) (by omega) (by omega) hdvd
      push_cast at hzero
      exact fun t ht => hzero t (by omega)
    · obtain ⟨d, h4d⟩ : ∃ d, 4 * d = b + 7 := ⟨(b + 7) / 4, by omega⟩
      have hd_odd : Odd d := by rw [Nat.odd_iff]; omega
      have h7b : 7 ∣ b := ⟨b / 7, by omega⟩
      have hdvd : (4 * d - b) ∣ b * d := by
        rw [show 4 * d - b = 7 by omega]
        exact dvd_mul_of_dvd_left h7b d
      obtain ⟨_, hzero⟩ :=
        greedy_two_step_above (a := 4) (b := b) (d₁ := d)
          oddAbove_zero (by decide) hb_odd hd_odd
          (by omega) (by omega) (by omega) (by omega) hdvd
      push_cast at hzero
      exact fun t ht => hzero t (by omega)
    · have hmod8 : b % 8 = 7 := by omega
      have h5 := (four_div_mod120_props hmod8).1 h15
      obtain ⟨_, hzero⟩ :=
        four_div_seven_five_dvd_above oddAbove_zero hb_odd hb7 (by omega) hmod8 h5
      exact fun t ht => hzero t (by omega)
    · have hmod8 : b % 8 = 7 := by omega
      obtain ⟨_, hp7_23, hp120, hp71⟩ := four_div_mod120_props hmod8
      have hB₁_branch :
          let B₁ := b * ((b + 5) / 4)
          (B₁ % 30 = 11 ∨ B₁ % 30 = 21) ∨ B₁ % 30 = 9 ∨ (B₁ % 30 = 29 ∧ 7 ∣ B₁) := by
        dsimp only
        rcases h4step with h7_23 | h120 | h840
        · exact Or.inl (hp7_23 h7_23)
        · exact Or.inr (Or.inl (hp120 h120))
        · right; right
          have h29 := hp71 (by omega)
          have h7_B₁ : 7 ∣ b * ((b + 5) / 4) := by
            rcases h840 with h119 | h191 | h359 | h791
            · have h7b : 7 ∣ b := ⟨b / 7, by omega⟩
              exact dvd_mul_of_dvd_left h7b _
            · have h7d : 7 ∣ (b + 5) / 4 := ⟨((b + 5) / 4) / 7, by omega⟩
              exact dvd_mul_of_dvd_right h7d b
            · have h7d : 7 ∣ (b + 5) / 4 := ⟨((b + 5) / 4) / 7, by omega⟩
              exact dvd_mul_of_dvd_right h7d b
            · have h7b : 7 ∣ b := ⟨b / 7, by omega⟩
              exact dvd_mul_of_dvd_left h7b _
          exact ⟨h29, h7_B₁⟩
      exact (four_div_seven_four_step_above oddAbove_zero hb_odd hb7
        (by omega) hmod8 hB₁_branch).2.2.2
  exact ⟨hx, hall, eventually_atTop.mpr ⟨3, hall⟩⟩

/-- **Universal Even Numerator `a ≡ 4 (mod 6)` Exact 4-Step Family**:
Every `a / (6 * a * k + a - 3)` with `a % 6 = 4` and `1 ≤ k` is reduced and terminates in
exact 4 steps (`t ≥ 3`). -/
theorem erdos_282_even_four_mod_six_four_step {a k : ℕ} (ha_mod : a % 6 = 4) (hk : 1 ≤ k) :
    let b := 6 * a * k + a - 3
    Nat.Coprime a b ∧ Odd b ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) 0 ≠ 0 ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) 1 ≠ 0 ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) 2 ≠ 0 ∧
      (∀ t ≥ 3, greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) t = 0) ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) =ᶠ[atTop] 0 := by
  dsimp only
  let b := 6 * a * k + a - 3
  let d₁ := 6 * k + 1
  have h6ak : 6 * a ≤ 6 * a * k := Nat.le_mul_of_pos_right (6 * a) (by omega)
  have hmul6 : 6 * a * k = 6 * (a * k) := by ring
  have had_val : a * d₁ = 6 * a * k + a := by dsimp [d₁]; ring
  have had₁ : a * d₁ = b + 3 := by dsimp [b]; rw [had_val]; omega
  have hb_mod6 : b % 6 = 1 := by dsimp [b]; rw [hmul6]; omega
  have hb_odd : Odd b := by rw [Nat.odd_iff]; omega
  have hd₁_odd : Odd d₁ := ⟨3 * k, by dsimp [d₁]; ring⟩
  have hcop : Nat.Coprime a b := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    let g := Nat.gcd a b
    have hg_a : g ∣ a := Nat.gcd_dvd_left a b
    have hg_b : g ∣ b := Nat.gcd_dvd_right a b
    have hg_ad : g ∣ a * d₁ := dvd_mul_of_dvd_left hg_a d₁
    rw [had₁] at hg_ad
    have hg3 : g ∣ 3 := (Nat.dvd_add_iff_right hg_b).mpr hg_ad
    have hg_le : g ≤ 3 := Nat.le_of_dvd (by decide) hg3
    have hnot2 : ¬ (2 ∣ g) := fun h2 => by
      have := h2.trans hg_b
      have := Nat.odd_iff.mp hb_odd
      omega
    have hnot3 : ¬ (3 ∣ g) := fun h3 => by
      have := h3.trans hg_a
      omega
    omega
  let B₁ := b * d₁
  have hB₁_pos : 0 < B₁ := Nat.mul_pos (by dsimp [b]; omega) (by dsimp [d₁]; omega)
  have hB₁_odd : Odd B₁ := hb_odd.mul hd₁_odd
  have heq : (a * d₁ - b) * B₁ = 3 * (b * d₁) := by
    rw [show a * d₁ - b = 3 by omega]
  obtain ⟨hA₁, _, hne0, hstep⟩ :=
    greedy_step_above (a := a) (b := b) (d := d₁) (a' := 3) (b' := B₁)
      oddAbove_zero (by omega) (by dsimp [b]; omega) hd₁_odd (by dsimp [d₁]; omega)
      (by omega) (by omega) (by decide) hB₁_pos heq
  have hstep' : ∀ t, greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) (t + 1) =
      greedyUnitFractionRem ({ n | Odd n } \ {d₁}) ((3 : ℚ) / B₁) t := by
    intro t
    simpa using hstep t
  have hB₁_mod6 : B₁ % 6 = 1 := by
    simp [B₁, Nat.mul_mod, hb_mod6, show d₁ % 6 = 1 by dsimp [d₁]; omega]
  have h5_le_B₁ : 5 ≤ B₁ := by
    have : 5 ≤ b := by dsimp [b]; omega
    exact this.trans (Nat.le_mul_of_pos_right b (by dsimp [d₁]; omega))
  have h3d₁_le_B₁ : 3 * d₁ ≤ B₁ := Nat.mul_le_mul_right d₁ (by dsimp [b]; omega)
  obtain ⟨hne1, hne2, hzero⟩ :=
    three_div_one_mod_six_above hA₁ hB₁_odd h5_le_B₁ h3d₁_le_B₁ hB₁_mod6
  have hall : ∀ t ≥ 3, greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) t = 0 := by
    intro t ht
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [hstep' u]
    exact hzero u (by omega)
  exact ⟨hcop, hb_odd, hne0, by rw [hstep' 0]; exact hne1, by rw [hstep' 1]; exact hne2,
    hall, eventually_atTop.mpr ⟨3, hall⟩⟩

/-- **Universal Even Numerator `a ≡ 2 (mod 6)` Exact 4-Step Family**:
Every `a / (30 * a * k + 5 * a - 3)` with `a % 6 = 2` and `1 ≤ k` is reduced and terminates in
exact 4 steps (`t ≥ 3`). -/
theorem erdos_282_even_two_mod_six_four_step {a k : ℕ} (ha_mod : a % 6 = 2) (hk : 1 ≤ k) :
    let b := 30 * a * k + 5 * a - 3
    Nat.Coprime a b ∧ Odd b ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) 0 ≠ 0 ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) 1 ≠ 0 ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) 2 ≠ 0 ∧
      (∀ t ≥ 3, greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) t = 0) ∧
      greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) =ᶠ[atTop] 0 := by
  dsimp only
  let b := 30 * a * k + 5 * a - 3
  let d₁ := 30 * k + 5
  have h30ak : 30 * a ≤ 30 * a * k := Nat.le_mul_of_pos_right (30 * a) (by omega)
  have hmul30 : 30 * a * k = 30 * (a * k) := by ring
  have had_val : a * d₁ = 30 * a * k + 5 * a := by dsimp [d₁]; ring
  have had₁ : a * d₁ = b + 3 := by dsimp [b]; rw [had_val]; omega
  have hb_mod6 : b % 6 = 1 := by dsimp [b]; rw [hmul30]; omega
  have hb_odd : Odd b := by rw [Nat.odd_iff]; omega
  have hd₁_odd : Odd d₁ := ⟨15 * k + 2, by dsimp [d₁]; omega⟩
  have hcop : Nat.Coprime a b := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    let g := Nat.gcd a b
    have hg_a : g ∣ a := Nat.gcd_dvd_left a b
    have hg_b : g ∣ b := Nat.gcd_dvd_right a b
    have hg_ad : g ∣ a * d₁ := dvd_mul_of_dvd_left hg_a d₁
    rw [had₁] at hg_ad
    have hg3 : g ∣ 3 := (Nat.dvd_add_iff_right hg_b).mpr hg_ad
    have hg_le : g ≤ 3 := Nat.le_of_dvd (by decide) hg3
    have hnot2 : ¬ (2 ∣ g) := fun h2 => by
      have := h2.trans hg_b
      have := Nat.odd_iff.mp hb_odd
      omega
    have hnot3 : ¬ (3 ∣ g) := fun h3 => by
      have := h3.trans hg_a
      omega
    omega
  let B₁ := b * d₁
  have hB₁_pos : 0 < B₁ := Nat.mul_pos (by dsimp [b]; omega) (by dsimp [d₁]; omega)
  have hB₁_odd : Odd B₁ := hb_odd.mul hd₁_odd
  have heq : (a * d₁ - b) * B₁ = 3 * (b * d₁) := by
    rw [show a * d₁ - b = 3 by omega]
  obtain ⟨hA₁, _, hne0, hstep⟩ :=
    greedy_step_above (a := a) (b := b) (d := d₁) (a' := 3) (b' := B₁)
      oddAbove_zero (by omega) (by dsimp [b]; omega) hd₁_odd (by dsimp [d₁]; omega)
      (by omega) (by omega) (by decide) hB₁_pos heq
  have hstep' : ∀ t, greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) (t + 1) =
      greedyUnitFractionRem ({ n | Odd n } \ {d₁}) ((3 : ℚ) / B₁) t := by
    intro t
    simpa using hstep t
  have hB₁_mod30 : B₁ % 30 = 5 := by
    have hb30 : b % 30 = 1 ∨ b % 30 = 7 ∨ b % 30 = 13 ∨ b % 30 = 19 ∨ b % 30 = 25 := by omega
    have hd30 : d₁ % 30 = 5 := by dsimp [d₁]; omega
    rcases hb30 with h | h | h | h | h <;> simp [B₁, Nat.mul_mod, hd30, h]
  have h5_le_B₁ : 5 ≤ B₁ := by
    have : 5 ≤ b := by dsimp [b]; omega
    exact this.trans (Nat.le_mul_of_pos_right b (by dsimp [d₁]; omega))
  have h3d₁_le_B₁ : 3 * d₁ ≤ B₁ := Nat.mul_le_mul_right d₁ (by dsimp [b]; omega)
  obtain ⟨hne1, hne2, hzero⟩ :=
    three_div_sharp_three_step_above hA₁ hB₁_odd h5_le_B₁ h3d₁_le_B₁ (Or.inr (Or.inl hB₁_mod30))
  have hall : ∀ t ≥ 3, greedyUnitFractionRem { n | Odd n } ((a : ℚ) / b) t = 0 := by
    intro t ht
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [hstep' u]
    exact hzero u (by omega)
  exact ⟨hcop, hb_odd, hne0, by rw [hstep' 0]; exact hne1, by rw [hstep' 1]; exact hne2,
    hall, eventually_atTop.mpr ⟨3, hall⟩⟩

/- ## Section 6. Exact Periodicity & Kernel-Verified Asymptotic Residue Counts -/

lemma threeDivReducedCovered_congr {x y : ℕ} (h : x % 630 = y % 630) :
    ThreeDivReducedCovered x ↔ ThreeDivReducedCovered y := by
  have h6 : x % 6 = y % 6 := by omega
  have h30 : x % 30 = y % 30 := by omega
  have h90 : x % 90 = y % 90 := by omega
  unfold ThreeDivReducedCovered
  rw [h6, h30, h90, h]

theorem threeDivReducedCovered_periodic (b : ℕ) :
    ThreeDivReducedCovered (b + 630) ↔ ThreeDivReducedCovered b :=
  threeDivReducedCovered_congr (by omega)

theorem threeDivOddCovered_periodic (b : ℕ) :
    ThreeDivOddCovered (b + 630) ↔ ThreeDivOddCovered b := by
  have h3 : (b + 630) % 3 = b % 3 := by omega
  unfold ThreeDivOddCovered
  rw [h3, threeDivReducedCovered_periodic b]

theorem twoDivOddCovered_periodic (b : ℕ) :
    TwoDivOddCovered (b + 1260) ↔ TwoDivOddCovered b := by
  unfold TwoDivOddCovered
  have h12 : (b + 1260) % 12 = b % 12 := by omega
  rw [h12]
  by_cases h7_11 : b % 12 = 7 ∨ b % 12 = 11
  · have hb4 : b % 4 = 3 := by omega
    let d := (b + 3) / 2
    have hd_shift : (b + 1260 + 3) / 2 = d + 630 := by dsimp [d]; omega
    have hprod : (b + 1260) * (d + 630) = b * d + 630 * (b + 2 * d + 1260) := by ring
    have hmod : ((b + 1260) * ((b + 1260 + 3) / 2)) % 630 = (b * d) % 630 := by
      rw [hd_shift, hprod, Nat.add_mul_mod_self_left]
    have hiff := threeDivReducedCovered_congr hmod
    dsimp [d] at hiff
    rw [hiff]
  · tauto

theorem fourDivFourStepCovered_periodic (b : ℕ) :
    FourDivFourStepCovered (b + 840) ↔ FourDivFourStepCovered b := by
  have h8 : (b + 840) % 8 = b % 8 := by omega
  have h40 : (b + 840) % 40 = b % 40 := by omega
  have h56 : (b + 840) % 56 = b % 56 := by omega
  have h120 : (b + 840) % 120 = b % 120 := by omega
  have h840 : (b + 840) % 840 = b % 840 := by omega
  unfold FourDivFourStepCovered
  rw [h8, h40, h56, h120, h840]

set_option maxRecDepth 8192

/-- Total reduced odd residue classes (`gcd(3, b) = 1`, `Odd b`) modulo `630` is `210`. -/
theorem three_div_reduced_total_mod_630 :
    ((Finset.range 315).filter (fun k => (2 * k + 1) % 3 ≠ 0)).card = 210 := by
  decide +kernel

/-- Exact count of sharp 3-step reduced odd classes for `3 / b` modulo `630` is `147 / 210 = 7 / 10`. -/
theorem three_div_sharp_three_step_count_mod_630 :
    ((Finset.range 315).filter (fun k =>
      (2 * k + 1) % 3 ≠ 0 ∧
      ((2 * k + 1) % 6 = 1 ∨ (2 * k + 1) % 30 = 5 ∨ (2 * k + 1) % 30 = 11))).card = 147 := by
  decide +kernel

/-- Exact count of covered reduced odd classes for `3 / b` modulo `630` is `200 / 210 = 20 / 21`. -/
theorem three_div_reduced_covered_count_mod_630 :
    ((Finset.range 315).filter (fun k =>
      (2 * k + 1) % 3 ≠ 0 ∧ ThreeDivReducedCovered (2 * k + 1))).card = 200 := by
  decide +kernel

/-- Exact count of covered odd classes for `3 / b` modulo `630` is `305 / 315 = 61 / 63`. -/
theorem three_div_odd_covered_count_mod_630 :
    ((Finset.range 315).filter (fun k =>
      ThreeDivOddCovered (2 * k + 1))).card = 305 := by
  decide +kernel

/-- Exact count of covered odd classes for `2 / b` modulo `1260` is `600 / 630 = 20 / 21`. -/
theorem two_div_odd_covered_count_mod_1260 :
    ((Finset.range 630).filter (fun k =>
      TwoDivOddCovered (2 * k + 1))).card = 600 := by
  decide +kernel

/-- Exact count of `≤ 4`-step covered odd classes for `4 / b` modulo `840` is `320 / 420 = 16 / 21`. -/
theorem four_div_four_step_covered_count_mod_840 :
    ((Finset.range 420).filter (fun k =>
      FourDivFourStepCovered (2 * k + 1))).card = 320 := by
  decide +kernel

end OddGreedy.DirectSlices
