import Local

/-!
# Rational two-jets of the actual return polynomial

We keep the orbit over ℚ until an integral return is established. In particular
the integrality argument does not assume even a finite legal prefix.
-/
namespace OddGreedy.PowerTest.Jets
open Box42 Polynomial Finset Returns
noncomputable section
set_option maxHeartbeats 1800000

def B (r : ℕ) : ℕ → ℚ[X]
  | 0 => X
  | n+1 => C (cycle r n : ℚ)⁻¹ * (B r n * (B r n + C (cycle r (n+1) : ℚ)))

def value (r n : ℕ) (x : ℚ) := (B r n).eval x
def tangent (r n : ℕ) (x : ℚ) := (derivative (B r n)).eval x
def second (r n : ℕ) (x : ℚ) := (derivative (derivative (B r n))).eval x / 2

variable {r z : ℕ} {b : ℕ → ℕ}

lemma value_step (r n : ℕ) (x : ℚ) :
    value r (n+1) x = value r n x * (value r n x + cycle r (n+1)) / cycle r n := by
  simp only [value,B,eval_mul,eval_add,eval_C,div_eq_mul_inv]
  ring

lemma tangent_step (r n : ℕ) (x : ℚ) :
    tangent r (n+1) x = tangent r n x * (2 * value r n x + cycle r (n+1)) / cycle r n := by
  simp only [tangent,value,B,derivative_mul,derivative_add,derivative_C,zero_mul,add_zero,
    zero_add,eval_mul,eval_add,eval_C]
  ring

lemma second_step (r n : ℕ) (x : ℚ) :
    second r (n+1) x =
      ((2 * value r n x + cycle r (n+1)) * second r n x + tangent r n x ^ 2) / cycle r n := by
  simp only [second,tangent,value,B,derivative_mul,derivative_add,derivative_C,zero_mul,add_zero,
    zero_add,eval_mul,eval_add,eval_C]
  ring

/-- This is polynomial iteration, including before differentiation. -/
lemma compose (r j k : ℕ) : B r (8*j+k) = (B r k).comp (B r (8*j)) := by
  induction k with
  | zero => simp [B]
  | succ k ih =>
    rw [← Nat.add_assoc,B,ih,B]
    simp only [mul_comp,add_comp,C_comp,Nat.add_assoc,Box42.phase]

theorem iterate (r j : ℕ) (x : ℚ) : value r (8*j) x = (value r 8)^[j] x := by
  induction j with
  | zero => simp [value,B]
  | succ j ih =>
    rw [Nat.mul_succ,Function.iterate_succ_apply',← ih]
    unfold value
    rw [compose,eval_comp]

theorem chain_rule (r n : ℕ) (x : ℚ) :
    tangent r n x = ∏ i ∈ range n, (2 * value r i x + cycle r (i+1)) / cycle r i := by
  induction n with
  | zero => simp [tangent,B]
  | succ n ih => rw [tangent_step,prod_range_succ,ih,mul_div_assoc]

lemma back {x y : ℚ} {a c : ℕ} (hl : (a:ℚ)*y = x*(x+c)) (hy : y.den = 1) :
    x.den = 1 := by
  have he : x^2 = (a:ℚ)*y - x*c := by linear_combination -hl
  have hd : (x^2).den ∣ x.den := by
    rw [he]
    have h := (Rat.sub_den_dvd ((a:ℚ)*y) (x*c)).trans
      (Nat.mul_dvd_mul (Rat.mul_den_dvd _ _) (Rat.mul_den_dvd _ _))
    simpa [hy] using h
  rw [Rat.den_pow,pow_two] at hd
  exact Nat.eq_one_of_dvd_one ((Nat.mul_dvd_mul_iff_left x.den_pos).mp
    (by rw [mul_one]; exact hd))

def digits (r z n : ℕ) := (value r n z).num.natAbs

/-- Unbounded integral returns force an integral spine, with no unit assumptions. -/
lemma integral (hr : r < 5) (h : ∀ N, ∃ j ≥ N, (value r (8*j) z).den = 1) (n : ℕ) :
    value r n z = (digits r z n : ℚ) := by
  have ha := (properties r hr).1
  have hpos (k : ℕ) : 0 ≤ value r k z := by
    induction k with
    | zero => simp [value,B]
    | succ k ih => rw [value_step]; positivity
  obtain ⟨j,hj,hv⟩ := h n
  have hd : (value r n z).den = 1 := by
    apply Nat.decreasingInduction (n := 8*j) (motive := fun k _ => (value r k z).den = 1)
      _ hv (by omega)
    intro i _ hi
    apply back (a := cycle r i) (c := cycle r (i+1)) _ hi
    rw [value_step,mul_div_cancel₀ _ (by exact_mod_cast (ha.pos i).ne')]
  rw [Rat.den_eq_one_iff] at hd
  unfold digits
  rw [← Int.cast_natCast (R := ℚ) (value r n z).num.natAbs,Int.natCast_natAbs,abs_of_nonneg (Rat.num_nonneg.mpr (hpos n))]
  exact hd.symm

def Law (r : ℕ) (b : ℕ → ℕ) :=
  ∀ n, cycle r n * b (n+1) = b n * (b n + cycle r (n+1))

lemma orbit (hr : r < 5) (hb : b 0 = z) (hl : Law r b) (n : ℕ) :
    value r n z = (b n : ℚ) := by
  induction n with
  | zero => simp [value,B,hb]
  | succ n ih =>
    rw [value_step,ih,div_eq_iff (by exact_mod_cast ((properties r hr).1.pos n).ne'),mul_comm (b _ : ℚ) (cycle r n : ℚ)]
    exact_mod_cast (hl n).symm

lemma recovered (hr : r < 5) (he : ∀ n, value r n z = (b n : ℚ)) :
    b 0 = z ∧ Law r b := by
  refine ⟨by exact_mod_cast (show (b 0:ℚ) = z by rw [← he]; simp [value,B]),fun n => ?_⟩
  have hv := value_step r n z
  rw [he,he,eq_div_iff (by exact_mod_cast ((properties r hr).1.pos n).ne'),mul_comm (b _ : ℚ) (cycle r n : ℚ)] at hv
  exact_mod_cast hv

lemma den_frac (m : ℕ) {n : ℕ} (hn : 0 < n) :
    ((m:ℚ)/n).den = n / m.gcd n := by
  rw [Rat.natCast_div_eq_divInt,Rat.divInt_ofNat,Rat.den_mkRat,if_neg hn.ne',
    Int.natAbs_natCast,Nat.gcd_comm]

lemma den_full (m : ℕ) {n : ℕ} (hn : 0 < n) :
    ((m:ℚ)/n).den = n ↔ m.Coprime n := by
  rw [den_frac m hn]
  constructor
  · intro he
    have hp := Nat.gcd_pos_of_pos_right m hn
    exact Nat.coprime_iff_gcd_eq_one.mpr (by
      by_contra hh
      exact (Nat.div_lt_self hn (by omega : 1 < m.gcd n)).ne he)
  · intro hc
    rw [hc.gcd_eq_one,Nat.div_one]

def slope (r : ℕ) (b : ℕ → ℕ) (i : ℕ) := 2*b i + cycle r (i+1)
def firstNum (r : ℕ) (b : ℕ → ℕ) (n : ℕ) := ∏ i ∈ range n, slope r b i
def secondNum (r : ℕ) (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => cycle r n * (slope r b n * secondNum r b n + firstNum r b n ^ 2)

lemma leading_pos (hr : r < 5) (n : ℕ) : 0 < leading r n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos ih ((properties r hr).1.pos _)

lemma first_step (r : ℕ) (b : ℕ → ℕ) (n : ℕ) :
    firstNum r b (n+1) = firstNum r b n * slope r b n := prod_range_succ _ _

lemma fractions (hr : r < 5) (he : ∀ n, value r n z = (b n : ℚ)) (n : ℕ) :
    tangent r n z = (firstNum r b n : ℚ) / leading r n ∧
    second r n z = (secondNum r b n : ℚ) / (leading r n : ℚ)^2 := by
  induction n with
  | zero => simp [tangent,second,B,firstNum,secondNum,leading]
  | succ n ih =>
    have ha : (cycle r n:ℚ) ≠ 0 := by exact_mod_cast ((properties r hr).1.pos n).ne'
    have hp : (leading r n:ℚ) ≠ 0 := by exact_mod_cast (leading_pos hr n).ne'
    rw [tangent_step,second_step,ih.1,ih.2,he,leading,secondNum,first_step,slope]
    push_cast
    constructor <;> field_simp

theorem denominators (hr : r < 5) (he : ∀ n, value r n z = (b n : ℚ)) (n : ℕ) :
    (tangent r n z).den = leading r n / (firstNum r b n).gcd (leading r n) ∧
    (second r n z).den = leading r n ^ 2 / (secondNum r b n).gcd (leading r n ^ 2) := by
  rw [(fractions hr he n).1,(fractions hr he n).2,← Nat.cast_pow]
  exact ⟨den_frac _ (leading_pos hr _),den_frac _ (pow_pos (leading_pos hr _) _)⟩

end
end OddGreedy.PowerTest.Jets
