import BaseCycles

/-! # The three exact return recurrences and their square divisors -/

namespace OddGreedy.PowerTest.Returns
open Wide OddGreedy.PowerTest.Dyadic
set_option maxHeartbeats 1200000

def modulus (r : ℕ) : ℕ :=
  match r with
  | 0 => 2288
  | 1 => 936700
  | _ => 89623456

def mass (r : ℕ) : ℕ :=
  match r with
  | 0 => 19512
  | 1 => 8042392
  | _ => 757005177

def weight (r k : ℕ) := modulus r / cycle r k
def cost (r k : ℕ) := modulus r / (cycle r k * cycle r (k+1))
def total (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total r k + cost r k * cycle r k ^ 2

variable {r : ℕ} {b : ℕ → ℕ}

lemma tables (hr : r < 3) (k : ℕ) :
    weight r k * cycle r k = modulus r ∧
    cost r k * cycle r k = weight r (k+1) ∧
    cost r k * cycle r (k+1) = weight r k ∧
    (cycle r k).Coprime (cycle r (k+1)) := by
  have h : ∀ s : Fin 3, ∀ i : Fin 8, weight s i * cycle s i = modulus s ∧
      cost s i * cycle s i = weight s (i.val+1) ∧
      cost s i * cycle s (i.val+1) = weight s i ∧
      (cycle s i).Coprime (cycle s (i.val+1)) := by decide +kernel
  have hh := h ⟨r,hr⟩ ⟨k%8,by omega⟩
  dsimp only at hh
  unfold weight cost at hh ⊢
  rwa [mod_eight,← mod_eight r (k%8+1),show (k%8+1)%8 = (k+1)%8 by omega,mod_eight] at hh

lemma letter_dvd (hr : r < 3) (k : ℕ) : cycle r k ∣ modulus r :=
  ⟨weight r k,by rw [mul_comm,(tables hr k).1]⟩

lemma initial (hr : r < 3) : 0 < weight r 0 ∧ weight r 0 ∣ modulus r ∧
    286 ≤ 128*cap (cycle r) 0 ^ 3 ∧ total r 8 = mass r := by
  interval_cases r <;> decide +kernel

lemma law (h : Chain (cycle r) b) (i k : ℕ) :
    cycle r k * b (8*i+(k+1)) = b (8*i+k) * (b (8*i+k) + cycle r (k+1)) := by
  simpa only [Nat.add_assoc,Wide.phase] using h.law (8*i+k)

lemma divides (hr : r < 3) (h : Chain (cycle r) b) {i j : ℕ} (hij : i ≤ j) : b i ∣ b j := by
  have ha := (properties _ hr).1
  induction j,hij using Nat.le_induction with
  | base => exact dvd_rfl
  | succ j _ ih =>
    obtain ⟨d,_,_,_,he⟩ := (h.path ha).label ha j
    exact ih.trans ⟨d,he⟩

lemma strict (hr : r < 3) (h : Chain (cycle r) b) : StrictMono b := by
  have ha := (properties _ hr).1
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨d,_,hd,_,he⟩ := (h.path ha).label ha i
  rw [he]
  simpa using Nat.mul_lt_mul_of_pos_left (show 1 < d by omega) (h.adm i).2.1.pos

lemma increasing (hr : r < 3) (h : Chain (cycle r) b) : StrictMono (point b) :=
  fun _ _ he => strict hr h (Nat.mul_lt_mul_of_pos_left he (by decide : 0 < 8))

lemma margin (hr : r < 3) (h : Chain (cycle r) b) (i : ℕ) : 286 ≤ point b i :=
  (initial hr).2.2.1.trans ((h.adm 0).1.trans ((strict hr h).monotone (Nat.zero_le _)))

lemma local_unit (hr : r < 3) (h : Chain (cycle r) b) (i : ℕ) : (b i).Coprime (cycle r i) := by
  have hc := (tables hr i).2.2.2
  apply Nat.coprime_iff_gcd_eq_one.mpr
  have hl := Nat.gcd_dvd_left (b i) (cycle r i)
  have hu := Nat.gcd_dvd_right (b i) (cycle r i)
  have hd := (Nat.dvd_add_iff_right hl).mpr (hu.trans (h.adm i).2.2)
  exact Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hu hd)

lemma unit (hr : r < 3) (h : Chain (cycle r) b) (i : ℕ) : (b i).Coprime (modulus r) := by
  have hc (s : ℕ) : (b i).Coprime (cycle r s) := by
    have hu := local_unit hr h (8*i+s)
    rw [Wide.phase] at hu
    exact hu.of_dvd_left (divides hr h (by omega))
  have hh := (((((((hc 0).mul_right (hc 1)).mul_right (hc 2)).mul_right (hc 3)).mul_right
    (hc 4)).mul_right (hc 5)).mul_right (hc 6)).mul_right (hc 7)
  exact hh.of_dvd_right (by interval_cases r <;> decide +kernel)

lemma total_add (r i k : ℕ) : total r (8*i+k) = total r (8*i) + total r k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [← Nat.add_assoc,total,ih,total]
    unfold cost
    simp only [Nat.add_assoc,Wide.phase]

lemma sum_mass (hr : r < 3) (i : ℕ) : total r (8*i) = mass r*i := by
  induction i with
  | zero => simp [total]
  | succ i ih => rw [Nat.mul_succ,total_add,ih,Nat.mul_succ,(initial hr).2.2.2]

lemma telescope (hr : r < 3) (h : Chain (cycle r) b) (i k : ℕ) :
    weight r (k+1) * b (8*i+(k+1)) =
      weight r k * b (8*i+k) + cost r k * b (8*i+k)^2 := by
  rw [← (tables hr k).2.1,← (tables hr k).2.2.1,mul_assoc,law h]
  ring

lemma expansion (hr : r < 3) (h : Chain (cycle r) b) (i k : ℕ) :
    ∃ w, weight r k * b (8*i+k) = weight r 0*point b i + (point b i)^2 * w ∧
      cycle r 0 ^ 2*w ≡ total r k [MOD point b i] := by
  let x := point b i
  have hp : 0 < x := (h.adm _).2.1.pos
  have hu : x.Coprime (modulus r) := unit hr h _
  induction k with
  | zero => exact ⟨0,by rw [mul_zero,add_zero]; rfl,by rw [mul_zero,total]⟩
  | succ k ih =>
    obtain ⟨w,hw,hc⟩ := ih
    obtain ⟨e,he⟩ := divides hr h (Nat.le_add_right (8*i) k)
    change b (8*i+k) = x*e at he
    change weight r k * b (8*i+k) = weight r 0*x + x^2*w at hw
    have hn : weight r k * e = weight r 0 + x*w := by
      apply Nat.mul_left_cancel hp
      rw [he] at hw
      linear_combination (norm := ring) hw
    have hl : weight r k * e ≡ weight r 0 [MOD x] := by rw [hn]; simp [Nat.ModEq]
    have hm : cycle r 0*e ≡ cycle r k [MOD x] := by
      apply Nat.ModEq.cancel_left_of_coprime
        (hu.of_dvd_right (show weight r k ∣ modulus r from ⟨_,(tables hr k).1.symm⟩)).gcd_eq_one
      rw [mul_left_comm,(tables hr k).1,← (tables hr 0).1,mul_comm (weight r 0)]
      exact hl.mul_left _
    refine ⟨w+cost r k*e^2,?_,?_⟩
    · rw [telescope hr h,hw,he]
      change _ = weight r 0*x+x^2*_
      ring
    rw [mul_add,total]
    apply hc.add
    convert (hm.pow 2).mul_left (cost r k) using 1
    ring

/-- Full turns give a square divisor with the first residue of its quotient. -/
theorem turns (hr : r < 3) (h : Chain (cycle r) b) (i l : ℕ) :
    ∃ w, point b (i+l) = point b i + point b i ^ 2 * w ∧
      cycle r 0 ^ 2 * (weight r 0 * w) ≡ mass r*l [MOD point b i] := by
  obtain ⟨w,hw,hc⟩ := expansion hr h i (8*l)
  have hw₀ : weight r (8*l) = weight r 0 := congrArg (fun k => modulus r / k) (Wide.phase r l 0)
  rw [hw₀] at hw
  rw [sum_mass hr] at hc
  have hu := ((unit hr h (8*i)).of_dvd_right (initial hr).2.1).symm.pow_right 2
  have hd : weight r 0 ∣ point b i ^ 2 * w :=
    (Nat.dvd_add_iff_right (dvd_mul_right (weight r 0) (point b i))).mpr
      (show weight r 0 ∣ weight r 0 * point b i + point b i ^ 2 * w by rw [← hw]; exact dvd_mul_right _ _)
  obtain ⟨u,rfl⟩ := hu.dvd_of_dvd_mul_left hd
  refine ⟨u,?_,hc⟩
  apply Nat.mul_left_cancel (initial hr).1
  change weight r 0 * b (8*(i+l)) = _
  rw [mul_add 8,hw,mul_add]
  ring

lemma square_dvd (hr : r < 3) (h : Chain (cycle r) b) {i j : ℕ} (hij : i < j) :
    point b i ^ 2 ∣ point b j - point b i := by
  obtain ⟨w,he,_⟩ := turns hr h i (j-i)
  rw [Nat.add_sub_of_le hij.le] at he
  rw [he,Nat.add_sub_cancel_left]
  exact dvd_mul_right _ _

end OddGreedy.PowerTest.Returns
