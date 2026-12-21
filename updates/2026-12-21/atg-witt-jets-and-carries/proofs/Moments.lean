import Carry

/-!
# Trace, weighted order and quadratic cancellation

Subtract the central row from every normalized second derivative.
The resulting sum depends only on the first derivative squared and
the spacing. Neither the second derivative nor the trace survives.
-/
namespace OddGreedy.PowerTest.Jets
open Box42 Returns Finset
noncomputable section
set_option maxHeartbeats 1800000

lemma quadratic_sum (n : ℕ) (A B C : ℚ) :
    6 * ∑ i ∈ range (n+1), (A*(i:ℚ)^2 + B*i + C) =
      A*n*(n+1)*(2*(n:ℚ)+1) + 3*B*n*(n+1) + 6*C*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring

lemma order_cast {m t a : ℕ} (ha : a ≤ 2*t) (i : ℕ) :
    (row m t a i:ℚ) = 2*m*(t:ℚ) + a*((i:ℚ)-m) := by
  unfold row
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub ha]
  push_cast
  ring

def indexFactor (m : ℕ) : ℚ := (2*(m:ℚ))*(2*m+1)*(2*m+2)

/-- The trace and the weighted order in the degree 2m monomial flag. -/
theorem moments {m t a : ℕ} (ha : a ≤ 2*t) :
    (∑ i ∈ range (2*m+1), (row m t a i:ℚ)) = (2*m+1)*(2*m*(t:ℚ)) ∧
    6 * (∑ i ∈ range (2*m+1), (row m t a i:ℚ)*(2*(i:ℚ)-2*m)) = indexFactor m * a := by
  constructor
  · have hs := quadratic_sum (2*m) 0 a (2*m*(t:ℚ)-a*m)
    have he (i : ℕ) : (row m t a i:ℚ) = 0*(i:ℚ)^2 + a*(i:ℚ) + (2*m*(t:ℚ)-a*m) := by
      rw [order_cast ha]
      ring
    simp_rw [he]
    push_cast at hs
    linear_combination hs/6
  · let B : ℚ := 4*m*t-4*m*a
    let C : ℚ := -2*m*(2*m*(t:ℚ)-a*m)
    have he (i : ℕ) : (row m t a i:ℚ)*(2*(i:ℚ)-2*m) =
        2*a*(i:ℚ)^2 + B*i + C := by
      rw [order_cast ha]
      unfold B C
      ring
    simp_rw [he]
    rw [quadratic_sum]
    unfold B C indexFactor
    push_cast
    ring

def scaledSecond (r n z k : ℕ) :=
  rowSecond r n z (k+2) / value r n z ^ k

lemma scaled_formula {r : ℕ} {b : ℕ → ℕ} (hr : r < 5) (h : Path (cycle r) b) (n k : ℕ) :
    scaledSecond r n (b 0) k =
      ((k:ℚ)+2)*(((k:ℚ)+1)*tangent r n (b 0)^2 + 2*b n*second r n (b 0))/2 := by
  have he := orbit hr rfl h.law
  obtain ⟨h₁,h₂⟩ := fractions hr he n
  have hb : (b n:ℚ) ≠ 0 := by exact_mod_cast (h.odd n).pos.ne'
  have hl : (leading r n:ℚ) ≠ 0 := by exact_mod_cast (leading_pos hr n).ne'
  rw [scaledSecond,(row_formula hr h n k).2,he,h₁,h₂,curvature]
  push_cast
  field_simp

/-- Every degree and phase. After removal of the center, the sum of
the scaled second jets is independent of both the order offset and H. -/
theorem trace_cancellation {r : ℕ} {b : ℕ → ℕ} (hr : r < 5) (h : Path (cycle r) b)
    (n m t a k : ℕ) (ha : a ≤ 2*t) :
    24 * (∑ i ∈ range (2*m+1),
      (scaledSecond r n (b 0) (k + row m t a i) - scaledSecond r n (b 0) (k+2*m*t))) =
    indexFactor m * (a:ℚ)^2 * tangent r n (b 0)^2 := by
  let D := tangent r n (b 0)^2
  let H := 2*(b n:ℚ)*second r n (b 0)
  let A := (a:ℚ)^2*D/2
  let B := (a:ℚ)*((2*(k+2*m*(t:ℚ))+3)*D+H)/2-2*m*A
  let C := -A*(m:ℚ)^2-B*m
  have he (i : ℕ) : scaledSecond r n (b 0) (k + row m t a i) -
      scaledSecond r n (b 0) (k+2*m*t) = A*(i:ℚ)^2+B*i+C := by
    rw [scaled_formula hr h,scaled_formula hr h,Nat.cast_add,order_cast ha]
    unfold C B A D H
    push_cast
    ring
  simp_rw [he]
  rw [show (24:ℚ) = 4*6 by norm_num,mul_assoc,quadratic_sum]
  unfold C indexFactor
  push_cast
  unfold A D
  ring

theorem carry_cancellation {r : ℕ} (hr : r < 5) {t : ℝ} (ht : Test (cycle r) t)
    (n m a k : ℕ) (U V u : ℝ) (ha : a ≤ 2*carry U V u) :
    let b := witness (cycle r) t
    24 * (∑ i ∈ range (2*m+1),
      (scaledSecond r n (b 0) (k + row m (carry U V u) a i) -
       scaledSecond r n (b 0) (k+2*m*carry U V u))) =
    indexFactor m * (a:ℚ)^2 * tangent r n (b 0)^2 :=
  trace_cancellation hr ((test_data (properties r hr).1 ht).chain.path (properties r hr).1)
    n m _ a k ha

end
end OddGreedy.PowerTest.Jets
