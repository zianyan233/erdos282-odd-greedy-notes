import AuditR2
import R3Pair
import FourSign

/-!
# Excluding alternating odd pairs

For odd m and two consecutive rises m → E → m+2 four indices apart,
either E repeats, or one of the two even centers is off-center. The
off-center congruence leaves two cases. In one, the denominator returns
modulo 3. In the other, both centers give the same Jacobi sign.
-/

namespace OddGreedy.Four
open OddAudit

set_option maxHeartbeats 2000000 in
private lemma mod_three : ∀ x z y b d e : ZMod 3,
    (x = 0 ∧ z = 2 ∨ x = 2 ∧ z = 0) →
    x*d = b+y → y*e = b*d+z → b*d*e ≠ 0 → b*d*e = b := by
  decide +kernel

private theorem same_sign {m y : ℕ} (hm : Odd m) (h : m % 12 = 11)
    (hy : y = m + 1 ∨ y = m + 3) :
    jacobiSym 2 m * jacobiSym ((y/2 : ℕ) : ℤ) m = 1 := by
  have he : (2 : ℤ) * ((y/2 : ℕ) : ℤ) = ↑y := by omega
  rw [← jacobiSym.mul_left,he]
  rcases hy with hy|hy
  · have h' : jacobiSym (y : ℤ) m = jacobiSym 1 m := by
      apply jacobiSym.mod_left'
      apply Int.ModEq.symm
      apply Int.modEq_iff_dvd.mpr
      rw [hy,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    rw [h',jacobiSym.one_left]
  · have h' : jacobiSym (y : ℤ) m = jacobiSym (↑(3 : ℕ)) m := by
      apply jacobiSym.mod_left'
      apply Int.ModEq.symm
      apply Int.modEq_iff_dvd.mpr
      rw [hy,Nat.cast_add,add_sub_cancel_right]
    rw [h',jacobiSym.mod_right' 3 hm,show m % (4*3) = 11 by omega]
    norm_num

variable {a b d g : ℕ → ℕ} (h : Trace a b d g)
include h

private lemma step3 (i : ℕ) (h₁ : g i = 1) :
    (a i : ZMod 3)*d i = b i+a (i+1) ∧
    (b i : ZMod 3)*d i = b (i+1) := by
  have he := (h.step i).eq
  have hf := (h.step i).eq'
  rw [h₁,one_mul] at he hf
  constructor
  · exact_mod_cast congrArg (fun x : ℕ => (x : ZMod 3)) he
  · exact_mod_cast congrArg (fun x : ℕ => (x : ZMod 3)) hf

private lemma pair3 (i : ℕ) (h₁ : g i = 1) (h₂ : g (i+1) = 1)
    (e : (a i : ZMod 3) = 0 ∧ (a (i+2) : ZMod 3) = 2 ∨
         (a i : ZMod 3) = 2 ∧ (a (i+2) : ZMod 3) = 0)
    (b₂ : (b (i+2) : ZMod 3) ≠ 0) :
    (b (i+2) : ZMod 3) = b i := by
  obtain ⟨u,v⟩ := step3 h i h₁
  obtain ⟨w,s⟩ := step3 h (i+1) h₂
  rw [← v] at s w
  rw [← s] at b₂ ⊢
  exact mod_three _ _ _ _ _ _ e u w b₂

private lemma return3 (i : ℕ) (one : ∀ j < 5, g (i+j) = 1)
    (inc : a (i+2) = a i+2) (back : a (i+4) = a i) (h₃ : 3 ∣ a i) :
    a (i+5)%3 = a (i+1)%3 := by
  have a₀ := (ZMod.natCast_eq_zero_iff _ _).mpr h₃
  have a₂ : (a (i+2) : ZMod 3) = 2 := by
    rw [inc,Nat.cast_add,a₀,zero_add,Nat.cast_ofNat]
  have a₄ : (a (i+4) : ZMod 3) = 0 := by rw [back,a₀]
  have b₄ : (b (i+4) : ZMod 3) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun e => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3)
      (show 3 ∣ a (i+4) by rw [back]; exact h₃) e (h.step (i+4)).ab
  have e : (b (i+4) : ZMod 3) = b (i+2) :=
    pair3 h (i+2) (one 2 (by decide)) (one 3 (by decide)) (.inr ⟨a₂,a₄⟩) b₄
  have f := pair3 h i (one 0 (by decide)) (one 1 (by decide)) (.inl ⟨a₀,a₂⟩)
    (by rw [← e]; exact b₄)
  have u := (step3 h i (one 0 (by decide))).1
  have v := (step3 h (i+4) (one 4 (by decide))).1
  rw [a₄,zero_mul,e,f] at v
  rw [a₀,zero_mul] at u
  rw [← ZMod.natCast_eq_natCast_iff']
  exact add_left_cancel (v.symm.trans u)

private lemma options (i : ℕ) (up : ∀ j, i ≤ j → j < i+2 → a (j+1) ≤ a j +3)
    (ho : Odd (a i)) (h₁ : g i = 1) (h₂ : g (i+1) = 1)
    (inc : a (i+2) = a i+2) :
    a (i+1) = a i+1 ∨ (a (i+1)+1 = a i ∧ a i%12=3) ∨
      (a (i+1) = a i+3 ∧ a i%12=11) := by
  have e := h.parity i
  unfold T at e
  rw [Nat.mul_mod,Nat.odd_iff.mp (h.odd_cost _),Nat.mul_mod (cost g (i+1)),
    Nat.odd_iff.mp (h.odd_cost _)] at e
  have ev : a i % 2 + a (i+1) % 2 = 1 := by simpa using e
  have u := up i (by omega) (by omega)
  have v : a (i+2) ≤ a (i+1)+3 := up (i+1) (by omega) (by omega)
  have od := Nat.odd_iff.mp ho
  by_cases hc : a (i+1) = a i+1
  · exact .inl hc
  have := offCenter h i ho h₁ h₂ inc (by omega)
  omega

/-- Only six consecutive cancellation-free steps are needed. -/
theorem alt_short (i : ℕ)
    (up : ∀ j, i ≤ j → j < i+6 → a (j+1) ≤ a j +3)
    (ho : Odd (a i))
    (one : ∀ j < 6, g (i+j) = 1) (p₀ : a (i+4) = a i)
    (p₂ : a (i+6) = a (i+2))
    (inc : a i+2 = a (i+2) ∨ a i+6 = a (i+2)) : False := by
  have five : ∀ j < 5, g (i+j) = 1 := fun j hj => one j (by omega)
  have diff : a (i+5) ≠ a (i+1) := noRepeat h i ho five p₀
  have gain : a (i+2) = a i+2 := by
    have u := up i (by omega) (by omega)
    have v : a (i+2) ≤ a (i+1)+3 := up (i+1) (by omega) (by omega)
    have w : a (i+5) ≤ a (i+4)+3 := up (i+4) (by omega) (by omega)
    have t : a (i+6) ≤ a (i+5)+3 := up (i+5) (by omega) (by omega)
    omega
  have e := options h i (fun j hj hk => up j hj (by omega)) ho (one 0 (by decide)) (one 1 (by decide)) gain
  have f := options h (i+4) (fun j hj hk => up j (by omega) (by omega)) (p₀.symm ▸ ho) (one 4 (by decide)) (one 5 (by decide))
    (by rw [show i+4+2 = i+6 by rfl,p₀,p₂,gain])
  rw [show i+4+1=i+5 by rfl,p₀] at f
  have mod11 : a i % 12 = 11 := by
    by_cases h₃ : 3 ∣ a i
    · have := return3 h i five gain p₀ h₃
      omega
    omega
  have s₀ : jacobiSym 2 (a i) * sign a i = 1 := same_sign ho mod11 (by omega)
  have s₄ : jacobiSym 2 (a i) * sign a (i+4) = 1 := by
    unfold sign
    rw [p₀,show i+4+1=i+5 by rfl]
    exact same_sign ho mod11 (by omega)
  rw [flip h ho five,mul_neg,s₀] at s₄
  omega

theorem alt (up : ∀ i, a (i+1) ≤ a i+3) (i : ℕ) (ho : Odd (a i))
    (one : ∀ j < 10, g (i+j) = 1)
    (periodic : ∀ j ≤ 3, a (i+2*j) = a (i+2*j+4))
    (inc : a i+2 = a (i+2) ∨ a i+6 = a (i+2)) : False :=
  alt_short h i (fun j _ _ => up j) ho (fun j hj => one j (by omega))
    (periodic 0 (by decide)).symm (periodic 1 (by decide)).symm inc

#print axioms alt_short
#print axioms alt
end OddGreedy.Four
