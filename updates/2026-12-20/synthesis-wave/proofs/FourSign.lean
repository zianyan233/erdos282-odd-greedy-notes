import AuditR2

/-!
# Local sign transport and the residues of an off-center gain

The Jacobi transport argument is adapted from lab-A's AuditSymbolR2.
Only the specified five edges must have cancellation one.
-/

namespace OddGreedy.Four
open OddAudit

private theorem neg_one_mod (m : ℕ) (hm : 0 < m) :
    jacobiSym (m : ℤ) (4*m-1) = 1 := by
  obtain ⟨f,u,hu,hf⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have ho : Odd (4*m-1) := Nat.odd_iff.mpr (by omega)
  have h₄ : (4*m-1)%4 = 3 := by omega
  have h₂ : jacobiSym 2 (4*m-1) ^ f = 1 := by
    cases f with
    | zero => simp
    | succ f =>
      rw [pow_succ] at hf
      have h₈ : (4*m-1)%8 = 7 := by
        have he : 2 ∣ m := by rw [hf]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        omega
      rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [h₈,Nat.odd_iff.mp ho]
  have hneg : jacobiSym ((4*m-1 : ℕ) : ℤ) u = jacobiSym (-1) u := by
    apply jacobiSym.mod_left'
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [Nat.cast_sub (by omega : 1 ≤ 4*m),Nat.cast_one,sub_neg_eq_add,sub_add_cancel,Nat.cast_mul]
    exact dvd_mul_of_dvd_right (by exact_mod_cast (show u ∣ m by rw [hf]; exact dvd_mul_left _ _)) _
  nth_rw 1 [hf]
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.pow_left,
    h₂,one_mul]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hu) with hu'|hu'
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four hu' ho,hneg,
      jacobiSym.at_neg_one hu,ZMod.χ₄_nat_one_mod_four hu']
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four hu' h₄,hneg,
      jacobiSym.at_neg_one hu,ZMod.χ₄_nat_three_mod_four hu']
    norm_num

private theorem right_sq {m u v : ℕ} (hu : Odd u) (hv : Odd v) (hc : m.Coprime v) :
    jacobiSym (m : ℤ) (u*v^2) = jacobiSym (m : ℤ) u := by
  have h₁ : u ≠ 0 := by have := Nat.odd_iff.mp hu; omega
  have h₂ : v^2 ≠ 0 := pow_ne_zero _ (by have := Nat.odd_iff.mp hv; omega)
  have h₃ : Int.gcd (↑m) v = 1 := by simpa [Int.gcd] using hc.gcd_eq_one
  rw [jacobiSym.mul_right' _ h₁ h₂,jacobiSym.pow_right,jacobiSym.sq_one h₃,mul_one]

/-- Transport a sign across the even middle term. -/
private theorem even_middle {m u v x y : ℕ} (hm : 0 < m)
    (hu : Odd u) (hv : Odd v) (hx : Odd x) (hy : Odd y)
    (hcx : m.Coprime x) (hcy : m.Coprime y)
    (hd : 4*m ∣ u*x^2+v*y^2) :
    jacobiSym (m : ℤ) v = jacobiSym (m : ℤ) u := by
  have h₁ := hu.mul (hx.pow (n := 2))
  have h₂ := hv.mul (hy.pow (n := 2))
  have h₃ : Odd (4*m-1) := Nat.odd_iff.mpr (by omega)
  have he : (v*y^2) % (4*m) = (u*x^2*(4*m-1)) % (4*m) := by
    rw [← ZMod.natCast_eq_natCast_iff']
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add] at hz
    rw [Nat.cast_mul (u*x^2),Nat.cast_sub (by omega : 1 ≤ 4*m),ZMod.natCast_self,Nat.cast_one]
    linear_combination hz
  have hh : jacobiSym (m : ℤ) (v*y^2) = jacobiSym (m : ℤ) (u*x^2*(4*m-1)) := by
    rw [jacobiSym.mod_right' m h₂,jacobiSym.mod_right' m (h₁.mul h₃),he]
  rw [right_sq hv hy hcy,jacobiSym.mul_right' _
    (by have := Nat.odd_iff.mp h₁; omega) (by omega),neg_one_mod _ hm,mul_one,
    right_sq hu hx hcx] at hh
  exact hh

/-- Transport across an odd middle term. -/
private theorem odd_middle {m u v x y : ℕ} (_hm : Odd m)
    (hcx : m.Coprime x) (hcy : m.Coprime y)
    (hd : m ∣ u*x^2+v*y^2) :
    jacobiSym (v : ℤ) m = jacobiSym (-1) m * jacobiSym (u : ℤ) m := by
  have he : jacobiSym ((v : ℤ)*y^2) m = jacobiSym (-((u : ℤ)*x^2)) m := by
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [neg_sub_left]
    exact dvd_neg.mpr (by rw [add_comm]; exact_mod_cast hd)
  have h₁ : Int.gcd (↑x) m = 1 := by simpa [Int.gcd] using hcx.symm.gcd_eq_one
  have h₂ : Int.gcd (↑y) m = 1 := by simpa [Int.gcd] using hcy.symm.gcd_eq_one
  rw [jacobiSym.mul_left,jacobiSym.sq_one' h₂,mul_one,← neg_one_mul,jacobiSym.mul_left,
    jacobiSym.mul_left,jacobiSym.sq_one' h₁,mul_one] at he
  exact he


variable {a b d g : ℕ → ℕ} (h : Trace a b d g)
include h

private lemma square_pair (i : ℕ) (h₁ : g i = 1) (h₂ : g (i+1) = 1) :
    ∃ x y : ℕ, Odd x ∧ Odd y ∧ (a (i+1)).Coprime x ∧ (a (i+1)).Coprime y ∧
    2*a (i+1) ∣ a i*x^2 + a (i+2)*y^2 := by
  have hd := (h.step i).eq'
  rw [h₁,one_mul] at hd
  refine ⟨d i,1,(h.step i).on',odd_one,(h.step i).ce.coprime_dvd_right
    (by rw [← hd]; exact dvd_mul_left _ _),Nat.coprime_one_right _,?_⟩
  have he : a i*d i^2 + a (i+2) = (d i+d (i+1))*a (i+1) := by
    have e := (h.step i).eq
    have f := (h.step (i+1)).eq
    rw [h₁,one_mul] at e
    rw [h₂,one_mul] at f
    nlinarith only [congrArg (· * d i) e,hd,f]
  rw [one_pow,mul_one,he]
  exact Nat.mul_dvd_mul (even_iff_two_dvd.mp
    ((h.step i).on'.add_odd (h.step (i+1)).on')) (dvd_refl _)

def sign (a : ℕ → ℕ) (i : ℕ) := jacobiSym ((a (i+1)/2 : ℕ) : ℤ) (a i)

private lemma num_parity (i : ℕ) : a i % 2 + a (i+1) % 2 = 1 := by
  have hh := h.parity i
  unfold T at hh
  rw [Nat.mul_mod,Nat.odd_iff.mp (h.odd_cost _),Nat.mul_mod (cost g (i+1)),
    Nat.odd_iff.mp (h.odd_cost _)] at hh
  simpa using hh

private lemma num_neg {i : ℕ} (ho : Odd (a i)) (h₁ : g i = 1) (h₂ : g (i+1) = 1) : Odd (a (i+2)) ∧ (a (i+2) + a i)%4 = 0 := by
  obtain ⟨x,y,hx,hy,_,_,hd⟩ := square_pair h i h₁ h₂
  have he : 2 ∣ a (i+1) := by have := Nat.odd_iff.mp ho; have := num_parity h i; omega
  have h₄ : 4 ∣ 2*a (i+1) := Nat.mul_dvd_mul (dvd_refl 2) he
  have hs (v : ℕ) (hv : Odd v) : v^2%4 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.odd_iff.mp hv
    rcases (show v%4 = 1 ∨ v%4 = 3 by omega) with e|e <;> rw [e]
  have hh := Nat.mod_eq_zero_of_dvd (h₄.trans hd)
  rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod (a (i+2)),hs x hx,hs y hy,mul_one,mul_one] at hh
  rw [Nat.odd_iff] at *
  omega

private lemma transport {i : ℕ} (ho : Odd (a i))
    (h₁ : g i = 1) (h₂ : g (i+1) = 1) (h₃ : g (i+2) = 1) :
    sign a (i+2) = jacobiSym (-1) (a (i+2)) * sign a i := by
  have hc := (num_neg h ho h₁ h₂).1
  have he : 2*(a (i+1)/2) = a (i+1) := by
    have := Nat.odd_iff.mp ho
    have := num_parity h i
    omega
  have hf : 2*(a (i+2+1)/2) = a (i+2+1) := by
    have := Nat.odd_iff.mp hc
    have := num_parity h (i+2)
    omega
  obtain ⟨x,y,hx,hy,hcx,hcy,hd⟩ := square_pair h i h₁ h₂
  have h₁ : a (i+1)/2 ∣ a (i+1) := ⟨2,by rw [mul_comm,he]⟩
  have hdiv : 4*(a (i+1)/2) ∣ a i*x^2+a (i+2)*y^2 := by
    rw [show 4*(a (i+1)/2) = 2*a (i+1) by omega]
    exact hd
  have hj := even_middle (show 0 < a (i+1)/2 by have := h.two (i+1); omega)
    ho hc hx hy (hcx.coprime_dvd_left h₁) (hcy.coprime_dvd_left h₁) hdiv
  obtain ⟨s,t,_,_,hs,ht,hh⟩ := square_pair h (i+1) h₂ h₃
  have h₃ : a (i+2) ∣ a (i+1)/2*s^2+a (i+2+1)/2*t^2 := by
    apply (mul_dvd_mul_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_add,← mul_assoc,he,← mul_assoc 2,hf]
    exact hh
  unfold sign
  rw [← hj]
  exact odd_middle hc hs ht h₃

lemma flip {i : ℕ} (ho : Odd (a i))
    (one : ∀ j < 5, g (i+j) = 1) : sign a (i+4) = - sign a i := by
  have r₀ : g i = 1 := one 0 (by decide)
  have r₁ := one 1 (by decide)
  have r₂ := one 2 (by decide)
  have r₃ := one 3 (by decide)
  have r₄ := one 4 (by decide)
  obtain ⟨hc,h₁⟩ := num_neg h ho r₀ r₁
  obtain ⟨hd,h₂⟩ := num_neg h hc r₂ r₃
  rw [show i+4 = i+2+2 by rfl,transport h hc r₂ r₃ r₄,transport h ho r₀ r₁ r₂,
    jacobiSym.at_neg_one hd,jacobiSym.at_neg_one hc]
  have := Nat.odd_iff.mp hc
  rcases (show a (i+2)%4 = 1 ∨ a (i+2)%4 = 3 by omega) with e|e
  · rw [ZMod.χ₄_nat_one_mod_four e,
        ZMod.χ₄_nat_three_mod_four (show a (i+2+2)%4=3 by omega)]
    ring
  · rw [ZMod.χ₄_nat_three_mod_four e,
        ZMod.χ₄_nat_one_mod_four (show a (i+2+2)%4=1 by omega)]
    ring



theorem noRepeat (i : ℕ) (ho : Odd (a i)) (one : ∀ j < 5, g (i+j) = 1)
    (e₁ : a (i+4) = a i) (e₂ : a (i+5) = a (i+1)) : False := by
  have hs := flip h ho one
  have he : sign a (i+4) = sign a i := by
    unfold sign
    rw [show i+4+1 = i+5 by rfl,e₁,e₂]
  have hc := (h.step i).reduced.coprime_dvd_right (dvd_mul_left _ (g i))
  have ht' : a (i+1)/2 ∣ a (i+1) := by
    refine ⟨2,?_⟩
    have := num_parity h i
    have := Nat.odd_iff.mp ho
    omega
  have hz : Int.gcd ((a (i+1)/2 : ℕ) : ℤ) (a i) = 1 := by
    simpa only [Int.gcd,Int.natAbs_natCast] using (hc.coprime_dvd_right ht').symm.gcd_eq_one
  have hj : sign a i = 1 ∨ sign a i = -1 := jacobiSym.eq_one_or_neg_one hz
  omega

omit h in
private lemma neg_three {m w : ℕ} (hm : Odd m) (h3 : ¬ 3 ∣ m)
    (hw : m ∣ w^2+3) : m % 3 = 1 := by
  have cop : w.Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hpw hpm
    have hv := (Nat.dvd_add_iff_right (dvd_pow hpw (by decide : 2 ≠ 0))).mpr (hpm.trans hw)
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hv
    exact h3 (he ▸ hpm)
  have hz : Int.gcd (w : ℤ) m = 1 := by simpa [Int.gcd] using cop.gcd_eq_one
  have hj : jacobiSym (-3) m = 1 := by
    rw [← jacobiSym.sq_one' hz]
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add]
    exact_mod_cast hw
  have he : jacobiSym (m : ℤ) 3 = 1 := by
    change jacobiSym (-((3 : ℕ) : ℤ)) m = 1 at hj
    rw [jacobiSym.neg _ hm] at hj
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hm) with hr|hr
    · rwa [ZMod.χ₄_nat_one_mod_four hr,one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) hr] at hj
    · rw [ZMod.χ₄_nat_three_mod_four hr,
        jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 3%4=3) hr] at hj
      omega
  by_contra hn
  have he' : jacobiSym (m : ℤ) 3 = jacobiSym 2 3 := by
    apply jacobiSym.mod_left'
    norm_num
    omega
  rw [he',jacobiSym.at_two (by decide : Odd 3), ZMod.χ₈_nat_eq_if_mod_eight] at he
  norm_num at he

theorem offCenter (i : ℕ) (ho : Odd (a i)) (h₁ : g i = 1) (h₂ : g (i+1) = 1)
    (he : a (i+2) = a i + 2) (hf : a (i+1) = a i + 3 ∨ a (i+1)+1 = a i) :
    a (i+1) % 12 = 2 := by
  have hd : 2*a (i+1) ∣ a i*d i^2 + a (i+2) := by
    have eq : a i*d i^2 + a (i+2) = (d i+d (i+1))*a (i+1) := by
      have e := (h.step i).eq
      have f := (h.step (i+1)).eq
      have t := (h.step i).eq'
      rw [h₁,one_mul] at e t
      rw [h₂,one_mul] at f
      nlinarith only [congrArg (· * d i) e,t,f]
    rw [eq]
    exact Nat.mul_dvd_mul (even_iff_two_dvd.mp
      ((h.step i).on'.add_odd (h.step (i+1)).on')) (dvd_refl _)
  have h3 : ¬ 3 ∣ a (i+1) := by
    intro hm
    rcases hf with hf|hf
    · exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3)
        (by omega : 3 ∣ a i) hm (Nat.coprime_mul_iff_right.mp (h.step i).reduced).2
    · exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) hm
        (by omega : 3 ∣ a (i+2)) (Nat.coprime_mul_iff_right.mp (h.step (i+1)).reduced).2
  have h4 : a (i+1) % 4 = 2 := by
    have oa := Nat.odd_iff.mp ho
    by_contra hn
    have h8 := Nat.mod_eq_zero_of_dvd ((show 8 ∣ 2*a (i+1) by omega).trans hd)
    have hs : d i^2 % 8 = 1 := by
      have od := Nat.odd_iff.mp (h.step i).on'
      rw [Nat.pow_mod]
      rcases (show d i%8=1 ∨ d i%8=3 ∨ d i%8=5 ∨ d i%8=7 by omega) with h|h|h|h <;> rw [h]
    rw [Nat.add_mod,Nat.mul_mod,hs,mul_one,Nat.mod_mod] at h8
    omega
  have hw : a (i+1) ∣ (a i*d i)^2 + 3 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_mul_left (a (i+1)) 2).trans hd)
    have hA : (a i : ZMod (a (i+1))) = -3 ∨ (a i : ZMod (a (i+1))) = 1 := by
      rcases hf with hf|hf
      · left
        have h' := congrArg (fun n : ℕ => (n : ZMod (a (i+1)))) hf
        push_cast at h'
        rw [ZMod.natCast_self] at h'
        linear_combination -h'
      · right
        have h' := congrArg (fun n : ℕ => (n : ZMod (a (i+1)))) hf
        push_cast at h'
        rw [ZMod.natCast_self] at h'
        linear_combination -h'
    rw [he] at hz
    push_cast at hz ⊢
    rcases hA with hA|hA <;> rw [hA] at hz ⊢
    · linear_combination -3*hz
    · linear_combination hz
  have hhalf : a (i+1)/2 ∣ a (i+1) := ⟨2,by omega⟩
  have hm := neg_three (Nat.odd_iff.mpr (show a (i+1)/2 % 2 = 1 by omega))
    (fun h' => h3 (h'.trans hhalf)) (hhalf.trans hw)
  omega

end OddGreedy.Four

#print axioms OddGreedy.Four.flip
#print axioms OddGreedy.Four.noRepeat
#print axioms OddGreedy.Four.offCenter
