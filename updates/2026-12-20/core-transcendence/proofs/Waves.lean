import Dyadic
import Series

/-!
# Approximating the normalized wave to arbitrary order on the eight-cycle
-/

namespace OddGreedy.PowerTest.Mahler
open OddGreedy.PowerTest.Dyadic Forced Filter Polynomial Topology
noncomputable section

def size (b : ℕ → ℕ) (i : ℕ) : ℝ := point b i
def Z (t : ℝ) (i : ℕ) := wave word (8*i) t
def unit (b : ℕ → ℕ) (t : ℝ) (i : ℕ) := Z t i / (2 * size b i)
def time (i : ℕ) := 2^(8*i)
def D := scale word 8
def alpha (t : ℝ) := t^255/(D:ℝ)

variable {b : ℕ → ℕ} {t : ℝ}

lemma size_base (h : Chain word b) : Base (size b) := by
  refine ⟨fun i => by unfold size point; exact_mod_cast (h.adm (8*i)).2.1.pos,?_⟩
  have ht : StrictMono (point b) := fun i j he => growth h (show 8*i < 8*j by omega)
  exact tendsto_natCast_atTop_atTop.comp ht.tendsto_atTop

lemma height (h : Chain word b) (n : ℕ) : 16 * 2^(2^n) ≤ b n := by
  induction n with
  | zero =>
    apply le_trans _ (h.adm 0).1
    decide
  | succ n ih =>
    have ht := Nat.mul_le_mul ih ih
    have hu := h.law n
    have hv := Nat.mul_le_mul_right (b (n+1)) (word_cap n)
    rw [pow_succ (2:ℕ) n,pow_mul]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16 by decide)
    calc
      _ = 16 * 2^(2^n) * (16 * 2^(2^n)) := by ring
      _ ≤ b n * b n := ht
      _ ≤ b n * (b n + word (n+1)) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ ≤ _ := hu ▸ hv

lemma shift (t : ℝ) (i j : ℕ) :
    Z t i ^ (2^j) = (scale word j : ℝ) * wave word (8*i+j) t := by
  induction j with
  | zero => simp [scale,Z]
  | succ j ih =>
    rw [pow_succ (2:ℕ) j,pow_mul,ih,mul_pow,word_ok.squaring,phase,scale,Nat.add_assoc]
    push_cast
    ring

lemma Dpos : 0 < D := word_ok.scale_pos _

lemma normalized (t : ℝ) (i : ℕ) :
    (Z t i)^255 / D = alpha t ^ time i := by
  induction i with
  | zero => simp [Z,alpha,time]
  | succ i ih =>
    have hh : Z t (i+1) = Z t i ^ 256 / D := by
      apply (eq_div_iff (by exact_mod_cast Dpos.ne' : (D:ℝ) ≠ 0)).mpr
      rw [mul_comm]
      exact (shift t i 8).symm
    have ht : time (i+1) = time i * 256 := by unfold time; rw [Nat.mul_succ,pow_add]; rfl
    rw [ht,pow_mul,← ih,hh,div_pow,div_pow,← pow_mul,← pow_mul,div_div]
    rw [← pow_succ]

lemma scaled_den (h : Chain word b) (j : ℕ) :
    ∃ P : ℚ[X], ∀ i, val (size b) P i * size b i ^ (2^j) = (b (8*i+j) : ℝ) := by
  induction j with
  | zero =>
    exact ⟨1,fun i => by simp [val,size,point]⟩
  | succ j ih =>
    obtain ⟨P,hP⟩ := ih
    let a := word j
    let c := word (j+1)
    refine ⟨C (a : ℚ)⁻¹ * P * (P + C (c : ℚ) * X^(2^j)),fun i => ?_⟩
    have ha : (a:ℝ) ≠ 0 := by exact_mod_cast (word_ok.pos j).ne'
    have hi : (a:ℝ)*b (8*i+(j+1)) =
        (b (8*i+j):ℝ) * ((b (8*i+j):ℝ)+c) := by exact_mod_cast law h i j
    rw [← hP] at hi
    have hb := ((size_base h).pos i).ne'
    simp only [val,eval₂_mul,eval₂_C,eval₂_add,eval₂_pow,eval₂_X,Rat.coe_castHom,
      Rat.cast_inv,Rat.cast_natCast,pow_succ (2:ℕ) j,pow_mul,inv_pow]
    unfold val at hi
    field_simp
    simpa only [one_div] using hi.symm

def error (b : ℕ → ℕ) (t : ℝ) (j i : ℕ) :=
  wave word (8*i+j) t - 2*(b (8*i+j):ℝ)

lemma offset (h : Chain word b) (ht : 0 ≤ t)
    (he : ∀ i, |wave word i t ^ 2 - square word i (b i)| ≤ 1) (j : ℕ) :
    Tendsto (error b t j) atTop (𝓝 (word (j+1) : ℝ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop N] with i hi
  let L := cap word (8*i+j)
  have hcap : N ≤ L := by
    have hc := Nat.lt_two_pow_self (n := 8*i+j)
    exact le_trans (by omega : N ≤ 2^(8*i+j))
      (Nat.le_mul_of_pos_right _ (word_ok.pos 0))
  have hl : 1 < (L:ℝ) * ε :=
    (div_lt_iff₀ hε).mp (hN.trans_le (by exact_mod_cast hcap))
  have hh := word_ok.center ht (8*i+j) _ L le_rfl (h.adm _).1 (he _)
  rw [Nat.add_assoc,phase,← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*L)] at hh
  rw [Real.dist_eq,error,sub_sub]
  by_contra! hn
  nlinarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) L)]

lemma series (h : Chain word b) (ht : 0 ≤ t)
    (he : ∀ i, |wave word i t ^ 2 - square word i (b i)| ≤ 1) (k : ℕ) :
    Approx (size b) (k+1) (unit b t) := by
  have hb := size_base h
  have hc (j) : Conv (error b t j) := ⟨_,offset h ht he j⟩
  have ht' : Conv (fun i => size b i * (unit b t i - 1)) := by
    convert (constant (1/2)).mul (hc 0) using 1
    funext i
    have hp := (hb.pos i).ne'
    unfold unit error Z
    rw [Nat.add_zero]
    change _ = (1:ℝ)/2 * (wave word (8*i) t - 2 * size b i)
    field_simp
  let m := 2^k
  apply power_root hb ht' k
  apply Approx.lower hb (k := m) _ (Nat.lt_two_pow_self (n := k))
  obtain ⟨P,hP⟩ := scaled_den h k
  refine ⟨C ((scale word k : ℚ) / 2^m) * C 2 * P,?_⟩
  convert (constant ((scale word k : ℝ)/2^m)).mul (hc k) using 1
  funext i
  have hp := (hb.pos i).ne'
  have hi : val (size b) P i * size b i ^ m = (b (8*i+k) : ℝ) := hP i
  simp only [unit,div_pow,mul_pow,shift,error,← hi,val,eval₂_mul,eval₂_C,Rat.coe_castHom,
    Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
  field_simp
  ring

end
end OddGreedy.PowerTest.Mahler
