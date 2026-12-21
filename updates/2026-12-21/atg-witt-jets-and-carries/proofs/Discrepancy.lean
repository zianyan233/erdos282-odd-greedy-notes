import WaveJet
import Legality

/-!
# Simultaneous separation for the real and arithmetic two-jets

Clear the actual two-jet of 2 Bₙ + Aₙ₊₁ by Lₙ². Its three integer
coordinates have controlled height. This allows the rational shifts
to depend on the same passing parameter as the real wave.
-/
namespace OddGreedy.PowerTest.Jets
open Box42 Returns Windows
noncomputable section
set_option maxHeartbeats 3000000

variable {r : ℕ} {b : ℕ → ℕ} {t : ℝ}

lemma num_growth (h : Path (cycle r) b) (n : ℕ) :
    firstNum r b n ≤ 2^n*b n*leading r n ∧
    secondNum r b n ≤ 4^n*b n*leading r n^2 := by
  induction n with
  | zero => simpa [firstNum,secondNum,leading] using (show 1 ≤ b 0 from (h.odd 0).pos)
  | succ n ih =>
    have hs : slope r b n ≤ 2*(b n+cycle r (n+1)) := by unfold slope; omega
    constructor
    · rw [first_step]
      apply (Nat.mul_le_mul ih.1 hs).trans
      rw [leading,pow_succ]
      exact le_of_eq (by linear_combination (norm := ring) 2^n*2*leading r n*(h.law n).symm)
    rw [secondNum]
    apply (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul hs ih.2)
      (Nat.pow_le_pow_left ih.1 2))).trans
    have he : (2^n*b n*leading r n)^2 ≤
        2*(b n+cycle r (n+1))*(4^n*b n*leading r n^2) := by
      rw [mul_pow,mul_pow,← pow_mul, mul_comm n 2,pow_mul,show (2:ℕ)^2 = 4 by rfl]
      calc
        _ = b n * (4^n*b n*leading r n^2) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    apply (Nat.mul_le_mul_left _ (Nat.add_le_add_left he _)).trans
    rw [leading,pow_succ]
    exact le_of_eq (by
      linear_combination (norm := ring) 4^n*4*leading r n^2*cycle r n*(h.law n).symm)

lemma leading_le (hr : r < 5) (n : ℕ) : leading r n ≤ scale (cycle r) n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [leading,scale,mul_comm (leading r n)]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide))
      (ih.trans (le_self_pow₀ ((properties r hr).1.scale_pos _) (by decide)))

def size0 (r : ℕ) (b : ℕ → ℕ) (n : ℕ) := (2*b n + cycle r (n+1))*leading r n^2
def size1 (r : ℕ) (b : ℕ → ℕ) (n : ℕ) := 2*firstNum r b n*leading r n
def size2 (r : ℕ) (b : ℕ → ℕ) (n : ℕ) := 4*secondNum r b n

lemma heights (hr : r < 5) (ht : Test (cycle r) t) (n : ℕ) :
    let b := witness (cycle r) t
    let y := t^(2^n)
    (leading r n:ℝ)^2 ≤ 4*y^5 ∧ (size0 r b n:ℝ) ≤ 4*y^5 ∧
    (size1 r b n:ℝ) ≤ 4*y^5 ∧ (size2 r b n:ℝ) ≤ 4*y^5 := by
  let b := witness (cycle r) t
  have ha := (properties r hr).1
  have hw := test_data ha ht
  have h : Chain (cycle r) b := hw.chain
  have h₁ : 2^n ≤ b n := by
    have hu : 2^(2^n) ≤ b n := by exact_mod_cast (size hw n).1
    exact (Nat.pow_le_pow_right (by decide) (Nat.lt_two_pow_self (n := n)).le).trans hu
  have h₂ : leading r n ≤ b n :=
    (leading_le hr n).trans ((Nat.le_mul_of_pos_left _ (show 0 < 4*cap (cycle r) n from
      Nat.mul_pos (by decide) ((ha.pos n).trans_le (ha.bound n)))).trans (scale_le hw n))
  have hp := (h.adm n).2.1.pos
  have hv : 2*b n + cycle r (n+1) ≤ 4*b n := by
    have := h.large ha n
    have := ha.gap n
    omega
  have hn := num_growth (h.path ha) n
  have h₃ : 4^n ≤ b n ^ 2 := by
    rw [show (4:ℕ) = 2^2 by rfl,← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left h₁ _
  have hu : (4:ℝ)*(b n:ℝ)^5 ≤ 4*(t^(2^n))^5 := by
    gcongr
    exact hw.upper n
  have ht₂ : leading r n^2 ≤ 4*b n^5 := (Nat.pow_le_pow_left h₂ 2).trans
    ((Nat.pow_le_pow_right hp (by decide)).trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hm₀ : size0 r b n ≤ 4*b n^5 := calc
    _ ≤ 4*b n * b n^2 := Nat.mul_le_mul hv (Nat.pow_le_pow_left h₂ _)
    _ = 4*b n^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))
  have hm₁ : size1 r b n ≤ 4*b n^5 := calc
    _ ≤ 4*(b n*b n*b n)*b n := Nat.mul_le_mul
      (Nat.mul_le_mul (by decide) (hn.1.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) h₂))) h₂
    _ = 4*b n^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide))
  have hm₂ : size2 r b n ≤ 4*b n^5 := calc
    _ ≤ 4*(b n^2*b n*b n^2) := Nat.mul_le_mul_left _ (hn.2.trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ h₃) (Nat.pow_le_pow_left h₂ _)))
    _ = _ := by ring
  exact ⟨le_trans (by exact_mod_cast ht₂) hu,le_trans (by exact_mod_cast hm₀) hu,
    le_trans (by exact_mod_cast hm₁) hu,le_trans (by exact_mod_cast hm₂) hu⟩

def discrepancy (r n z : ℕ) (f : ℝ → ℝ) (x : ℝ) (a b c d : ℤ) :=
  (a:ℝ)*(f x - (2*(value r n z:ℝ)+cycle r (n+1))) +
  (b:ℝ)*(deriv f x - 2*(tangent r n z:ℝ)) +
  (c:ℝ)*(deriv (deriv f) x - 4*(second r n z:ℝ)) + d

def constantTerm (r : ℕ) (b : ℕ → ℕ) (n : ℕ) (u v w d : ℤ) : ℤ :=
  d*(leading r n:ℤ)^2 - (u*size0 r b n + v*size1 r b n + w*size2 r b n)

lemma clear_jet (hr : r < 5) (h : Path (cycle r) b) (n : ℕ)
    (f : ℝ → ℝ) (x : ℝ) (u v w d : ℤ) :
    let L := (leading r n:ℤ)^2
    realForm (u*L) (v*L) (w*L) (constantTerm r b n u v w d) f x =
    discrepancy r n (b 0) f x u v w d * (leading r n:ℝ)^2 := by
  have he := orbit hr rfl h.law
  have hp : (leading r n:ℝ) ≠ 0 := by exact_mod_cast (leading_pos hr _).ne'
  dsimp only [realForm,constantTerm,discrepancy,size0,size1,size2]
  rw [he,(fractions hr he n).1,(fractions hr he n).2]
  push_cast
  field_simp
  ring

lemma cleared_small {x : ℝ} {n C : ℕ} (hx : 2 ≤ x) {u v w d : ℤ}
    (hh : FourSmall (x^C) u v w d)
    (hl : (leading r n:ℝ)^2 ≤ 4*(x^256)^5)
    (h₀ : (size0 r b n:ℝ) ≤ 4*(x^256)^5) (h₁ : (size1 r b n:ℝ) ≤ 4*(x^256)^5)
    (h₂ : (size2 r b n:ℝ) ≤ 4*(x^256)^5) :
    let L := (leading r n:ℤ)^2
    FourSmall (x^(C+1284)) (u*L) (v*L) (w*L) (constantTerm r b n u v w d) := by
  obtain ⟨hu,hv,hw,hd⟩ := hh
  let M := x^C * (4*(x^256)^5)
  have hm : 4*M ≤ x^(C+1284) := by
    rw [pow_add,show (1284:ℕ) = 4+256*5 by rfl,pow_add,pow_mul]
    calc
      _ = x^C * (2^4 * (x^256)^5) := by unfold M; ring
      _ ≤ _ := by gcongr
  have hb : M ≤ x^(C+1284) :=
    (le_mul_of_one_le_left (by unfold M; positivity) (by norm_num : (1:ℝ) ≤ 4)).trans hm
  have hc {z : ℤ} {q : ℝ} (hz : |(z:ℝ)| ≤ x^C) (hq : q ≤ 4*(x^256)^5) (hp : 0 ≤ q) :
      |(z:ℝ)*q| ≤ M := by
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_mul hz hq hp (by positivity)
  dsimp only [FourSmall,constantTerm]
  push_cast
  refine ⟨(hc hu hl (by positivity)).trans hb,(hc hv hl (by positivity)).trans hb,
    (hc hw hl (by positivity)).trans hb,?_⟩
  apply le_trans (abs_sub _ _) _
  apply le_trans (add_le_add (hc hd hl (by positivity)) (abs_add_le _ _)) _
  apply le_trans (add_le_add le_rfl (add_le_add (abs_add_le _ _) (hc hw h₂ (by positivity)))) _
  linarith [hc hu h₀ (by positivity),hc hv h₁ (by positivity)]

/-- Simultaneous integer linear forms in three discrepancies and 1.
The real jet is taken at the dyadic power X in the current window, the
rational jet at the original integer witness. Their variables are distinct. -/
theorem joint_jet_measure (C : ℕ) :
    ∃ E : ℕ, ∀ r < 5, ∀ t, Test (cycle r) t → ∀ n : ℕ,
      let x := t^(2^n)
      ∀ u v w d : ℤ, NontrivialForm u v w d → FourSmall (x^C) u v w d →
        1 < |discrepancy r (n+8) (witness (cycle r) t 0) (shifted (cycle r) n 8)
          x u v w d| * x^E := by
  obtain ⟨D,hD⟩ := cycle_jet_measure (C+1284)
  refine ⟨1284+D,fun r hr t ht n u v w d hne hh => ?_⟩
  let b := witness (cycle r) t
  let x := t^(2^n)
  let L := (leading r (n+8):ℤ)^2
  have ha := (properties r hr).1
  have hw := test_data ha ht
  have hx : 2 ≤ x := (size hw n).2.1
  have hp := leading_pos hr (n+8)
  have hL : L ≠ 0 := by unfold L; positivity
  have hne' : NontrivialForm (u*L) (v*L) (w*L) (constantTerm r b (n+8) u v w d) := by
    by_cases h : u = 0 ∧ v = 0 ∧ w = 0
    · obtain ⟨rfl,rfl,rfl⟩ := h
      simp only [NontrivialForm,ne_eq,not_true_eq_false,false_or] at hne
      exact .inr (.inr (.inr (by simpa [constantTerm,L] using mul_ne_zero hne hL)))
    simp only [NontrivialForm,ne_eq,mul_eq_zero,hL,or_false]
    tauto
  have hs := heights hr ht (n+8)
  dsimp only at hs
  rw [pow_add,pow_mul,show 2^8 = (256:ℕ) by rfl] at hs
  obtain ⟨hl,h₀,h₁,h₂⟩ := hs
  have hv := hD r hr t ht n _ _ _ _ hne' (cleared_small hx hh hl h₀ h₁ h₂)
  have hpath : Path (cycle r) b := hw.chain.path ha
  unfold L at hv
  rw [clear_jet hr hpath,abs_mul,abs_of_nonneg (sq_nonneg (leading r (n+8):ℝ))] at hv
  have hu : (leading r (n+8):ℝ)^2 ≤ x^1284 := by
    change _ ≤ 4*(x^256)^5 at hl
    rw [show (1284:ℕ) = 4+256*5 by rfl,pow_add,pow_mul]
    exact hl.trans (mul_le_mul_of_nonneg_right
      ((by norm_num : (4:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) hx _)) (by positivity))
  rw [pow_add,← mul_assoc]
  exact hv.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    (pow_nonneg (pow_nonneg hw.pos _) _))

end
end OddGreedy.PowerTest.Jets
