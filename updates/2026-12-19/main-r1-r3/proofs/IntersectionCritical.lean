import FormalConjectures.ErdosProblems.«282»

/-!
# Distinct critical images for arbitrary reduced words

For each step X ↦ X(X+r)/(ag) the unique finite critical point is
-r/2. Push its value through the rest of the word. There are as many
distinct pushed values as steps, even with arbitrary cancellation.
-/

namespace OddGreedy.Critical

structure Edge where
  a : ℕ
  g : ℕ
  r : ℕ
  ha : 1 < a
  hg : 0 < g
  hr : 0 < r
  red : a.Coprime r

def step (e : Edge) (x : ℚ) : ℚ := x * (x + e.r) / ((e.a * e.g : ℕ) : ℚ)

def critical (e : Edge) : ℚ :=
  -((e.r : ℚ)^2) / (((4:ℕ):ℚ) * ((e.a * e.g : ℕ) : ℚ))

theorem critical_eq (e : Edge) : critical e = step e (-(e.r : ℚ) / 2) := by
  unfold critical step
  push_cast
  ring

def run : List Edge → ℚ → ℚ
  | [], x => x
  | e :: l, x => run l (step e x)

def images : List Edge → List ℚ
  | [] => []
  | e :: l => run l (critical e) :: images l

variable {p : ℕ} [Fact p.Prime] {x y : ℚ}

lemma Edge.qpos (e : Edge) : 0 < e.a * e.g :=
  Nat.mul_pos (lt_trans (by decide) e.ha) e.hg

lemma critical_val (e : Edge) :
    padicValRat p (critical e) =
      2 * (padicValNat p e.r : ℤ) - (padicValNat p 4 + (padicValNat p (e.a*e.g) : ℤ)) := by
  have hr := e.hr
  have hq := e.qpos
  unfold critical
  rw [padicValRat.div (neg_ne_zero.mpr (by positivity)) (by positivity),
    padicValRat.neg, padicValRat.pow,
    padicValRat.mul (by positivity) (by positivity)]
  simp only [padicValRat.of_nat]
  norm_num

lemma critical_small (e : Edge) (h : p ∣ e.a) :
    padicValRat p (critical e) < -(padicValNat p 4 : ℤ) := by
  have hp : p.Prime := Fact.out
  have hn := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left h e.red)
  have hq : 1 ≤ padicValNat p (e.a*e.g) :=
    (padicValNat_dvd_iff_le e.qpos.ne').mp (by
      rw [pow_one]
      exact dvd_mul_of_dvd_left h _)
  rw [critical_val, padicValNat.eq_zero_of_not_dvd hn]
  omega

lemma step_negative (e : Edge) (hx : padicValRat p x < 0) :
    padicValRat p (step e x) =
      2 * padicValRat p x - padicValNat p (e.a*e.g) := by
  have hr := e.hr
  have hq := e.qpos
  have hx' : x ≠ 0 := by rintro rfl; simp at hx
  have hr' : 0 ≤ padicValRat p e.r := by rw [padicValRat.of_nat]; omega
  have hs : x + (e.r : ℚ) ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_left he, padicValRat.neg] at hx
    omega
  unfold step
  rw [padicValRat.div (mul_ne_zero hx' hs) (by positivity),
    padicValRat.mul hx' hs, padicValRat.add_eq_of_lt hs hx' (by positivity) (hx.trans_le hr'),
    padicValRat.of_nat]
  ring

lemma step_nonnegative (e : Edge) (hy : 0 ≤ padicValRat p y) :
    -(padicValNat p (e.a*e.g) : ℤ) ≤ padicValRat p (step e y) := by
  have hq := e.qpos
  have hr' : 0 ≤ padicValRat p e.r := by rw [padicValRat.of_nat]; omega
  unfold step
  by_cases h : y * (y + (e.r:ℚ)) = 0
  · rw [h, zero_div, padicValRat.zero]
    omega
  have hy' : y ≠ 0 := left_ne_zero_of_mul h
  have hs : y + (e.r:ℚ) ≠ 0 := right_ne_zero_of_mul h
  have ht := padicValRat.min_le_padicValRat_add (p := p) hs
  rw [padicValRat.div h (by positivity), padicValRat.mul hy' hs, padicValRat.of_nat]
  omega

lemma run_separates (l : List Edge) (hx : padicValRat p x < 0)
    (hy : padicValRat p x < padicValRat p y) : run l x ≠ run l y := by
  induction l generalizing x y with
  | nil => exact fun he => hy.ne (congrArg (padicValRat p) he)
  | cons e l ih =>
    rw [run, run]
    apply ih
    · rw [step_negative e hx]
      omega
    · rw [step_negative e hx]
      rcases lt_or_ge (padicValRat p y) 0 with h|h
      · rw [step_negative e h]
        omega
      · have := step_nonnegative e h
        omega

lemma outside (l : List Edge) (hx : padicValRat p x < -(padicValNat p 4 : ℤ)) :
    run l x ∉ images l := by
  induction l generalizing x with
  | nil => simp [images]
  | cons e l ih =>
    have h := step_negative e (show padicValRat p x < 0 by omega)
    rw [run, images, List.mem_cons]
    rintro (he|he)
    · have hc := critical_val (p := p) e
      exact run_separates (p := p) (x := step e x) (y := critical e) l
        (by omega) (by omega) he
    · exact ih (x := step e x) (by omega) he

theorem distinct_critical_images (l : List Edge) : (images l).Nodup := by
  induction l with
  | nil => simp [images]
  | cons e l ih =>
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd e.ha.ne'
    let : Fact q.Prime := ⟨hq⟩
    exact List.nodup_cons.mpr ⟨outside l (critical_small e hd), ih⟩

#print axioms critical_eq
#print axioms run_separates
#print axioms distinct_critical_images

end OddGreedy.Critical
