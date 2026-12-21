import Carry

/-!
# A centered Hermite–Padé relation of order 4d

The exact centered recursion depends only on u², where u = 1/(8b+4c).
The affine multiplicities d-1,d,d+1 on the scaled wave and its derivatives
give 2d+1 even columns for only 2d even conditions. This explains a
singularity in the simultaneous approximation experiment.
-/
namespace OddGreedy.PowerTest.Pade
open Box42 Jets Module
noncomputable section
set_option maxHeartbeats 1500000

def shift (a : ℕ → ℕ) (i : ℕ) : ℚ :=
  16 * (2*(a i:ℚ)*a (i+2) - (a (i+1):ℚ)^2)

def axis (a b : ℕ → ℕ) (i : ℕ) : ℝ := 2*(b i:ℝ)+a (i+1)
def coord (a b : ℕ → ℕ) (i : ℕ) : ℝ := 1/(4*axis a b i)
def normalized (a b : ℕ → ℕ) (t : ℝ) (i : ℕ) := wave a i t / axis a b i

/-- The normalization is exact for the witness at every position. -/
theorem centered {a : ℕ → ℕ} (ha : Word a) {t : ℝ} (ht : Test a t) (i : ℕ) :
    let b := witness a t
    let u := coord a b i
    let f := 1 + (shift a i:ℝ)*u^2
    f = 2*(a i:ℝ)*axis a b (i+1) / axis a b i ^ 2 ∧
    coord a b (i+1) = 8*(a i:ℝ)*u^2/f ∧
    normalized a b t i ^ 2 = f * normalized a b t (i+1) := by
  let b := witness a t
  have h : (a i:ℝ)*b (i+1) = (b i:ℝ)*((b i:ℝ)+a (i+1)) := by
    exact_mod_cast (test_data ha ht).chain.law i
  have ha' : (0:ℝ) < a i := by exact_mod_cast ha.pos _
  have hp (k : ℕ) : 0 < axis a b k := by
    unfold axis
    exact add_pos_of_nonneg_of_pos (by positivity) (by exact_mod_cast ha.pos _)
  have hi := (hp i).ne'
  have hj := (hp (i+1)).ne'
  have he : 1 + (shift a i:ℝ)*(coord a b i)^2 =
      2*(a i:ℝ)*axis a b (i+1) / axis a b i ^ 2 := by
    unfold coord
    field_simp
    unfold axis shift
    push_cast
    linear_combination -64*h
  unfold b at he hi hj
  refine ⟨he,?_,?_⟩
  · rw [he]
    unfold coord
    field_simp
    norm_num
  · rw [he]
    unfold normalized
    rw [div_pow,ha.squaring]
    field_simp

/-- Coefficients of the branch with constant 1 in x = u².
For H_i(x)^2 = (1+Kx) H_{i+1}(64a²x²/(1+Kx)²), the jth summand
uses the binomial expansion of (1+Kx)^(1-2j). -/
def coeff (a : ℕ → ℕ) (i : ℕ) : ℕ → ℚ
  | 0 => 1
  | n+1 =>
    let K := shift a i
    let rhs := (if n = 0 then K else 0) + ∑ l : Fin ((n+1)/2),
      coeff a (i+1) (l.val+1) * (64*(a i:ℚ)^2)^(l.val+1) *
      (-K)^(n+1-2*(l.val+1)) * Nat.choose (n-1) (n+1-2*(l.val+1))
    (rhs - ∑ l : Fin n, coeff a i (l.val+1)*coeff a i (n-l.val))/2
termination_by n => n
decreasing_by all_goals omega

/-- Even shifts of 1, H, H-uH', u²H''. The number of shifts of each
component comes from the four multiplicities 2m, 2m-1, 2m, 2m+1. -/
abbrev Col (m : ℕ) := Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin (m+1)

def translated (h : ℕ → ℚ) (j k : ℕ) :=
  if 2*j ≤ k ∧ k%2 = 0 then h (k/2-j) else 0

def column {m : ℕ} (h : ℕ → ℚ) (k : ℕ) : Col m → ℚ
  | .inl j => translated (fun n => if n = 0 then 1 else 0) j k
  | .inr (.inl j) => translated h j k
  | .inr (.inr (.inl j)) => translated (fun n => (1-2*(n:ℚ))*h n) j k
  | .inr (.inr (.inr j)) => translated (fun n => 2*(n:ℚ)*(2*(n:ℚ)-1)*h n) j k

def relation (m : ℕ) (h : ℕ → ℚ) :=
  ∃ w : Col m → ℚ, w ≠ 0 ∧ ∀ k < 8*m, ∑ j, column h k j * w j = 0

lemma even_relation (m : ℕ) (h : ℕ → ℚ) : relation m h := by
  let A : Matrix (Fin (4*m)) (Col m) ℚ := fun k j => column h (2*k.val) j
  have hd : finrank ℚ (Fin (4*m) → ℚ) < finrank ℚ (Col m → ℚ) := by
    simp only [finrank_pi,Col,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨w,hw,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin) hd)
  refine ⟨w,hne,fun k hk => ?_⟩
  by_cases he : k%2 = 0
  · have hv := congrFun (LinearMap.mem_ker.mp hw) (⟨k/2,by omega⟩ : Fin (4*m))
    change ∑ j, column h (2*(k/2)) j * w j = 0 at hv
    rwa [show 2*(k/2) = k by omega] at hv
  apply Finset.sum_eq_zero
  rintro (j|j|j|j) _ <;> simp [column,translated,he]

theorem affine_pade (a : ℕ → ℕ) (i m : ℕ) (hm : 1 ≤ m) :
    row m 1 1 (m-1) = 2*m-1 ∧ row m 1 1 m = 2*m ∧ row m 1 1 (m+1) = 2*m+1 ∧
    relation m (coeff a i) := by
  refine ⟨?_,?_,?_,even_relation _ _⟩ <;> unfold row <;> omega

end
end OddGreedy.PowerTest.Pade
