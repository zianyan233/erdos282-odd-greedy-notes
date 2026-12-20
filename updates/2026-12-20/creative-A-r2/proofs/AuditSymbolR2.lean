import AuditR2

/-!
A Jacobi symbol obstruction to periods shorter than eight and to periods
not divisible by eight. The cancellation at each step may be any square.
-/

namespace OddAudit.Trace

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
    (sqg : ∀ i, ∃ v : ℕ, g i = v^2)
include h sqg

lemma square_pair (i : ℕ) : ∃ x y : ℕ, Odd x ∧ Odd y ∧
    (a (i+1)).Coprime x ∧ (a (i+1)).Coprime y ∧
    2*a (i+1) ∣ a i*x^2 + a (i+2)*y^2 := by
  have he : a i * d i ^ 2 + g i * g (i+1) * a (i+2) =
      g i * (d i + d (i+1)) * a (i+1) := by
    apply Nat.eq_of_mul_eq_mul_left (h.cpos i)
    have hh := h.twoStep i
    simp only [T,cost] at hh
    nlinarith only [hh]
  have hc : g i ∣ d i ^ 2 := by
    apply ((h.step i).reduced.coprime_dvd_right (dvd_mul_right _ _)).symm.dvd_of_dvd_mul_left
    rw [Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_mul_right (g i) (g (i+1))) (a (i+2))),he]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨l,hl⟩ := sqg i
  obtain ⟨y,hy⟩ := sqg (i+1)
  rw [hl] at hc
  obtain ⟨x,hx⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hc
  have hy' : Odd y := (h.step (i+1)).odd.1.of_dvd_nat
    (by rw [hy,sq]; exact dvd_mul_left _ _)
  have hx' : Odd x := (h.step i).on'.of_dvd_nat (by rw [hx]; exact dvd_mul_left _ _)
  have hh : a i*x^2+a (i+2)*y^2 = (d i+d (i+1))*a (i+1) := by
    apply Nat.eq_of_mul_eq_mul_left (h.gpos i)
    rw [hy,hx,hl] at he
    rw [hl,hx]
    nlinarith only [he]
  have hdo : 2 ∣ d i + d (i+1) := by
    have := Nat.odd_iff.mp (h.step i).on'
    have := Nat.odd_iff.mp (h.step (i+1)).on'
    omega
  have hc' := (h.step (i+1)).reduced
  rw [hy,mul_comm] at hc'
  refine ⟨x,y,hx',hy',?_,hc'.coprime_dvd_right (dvd_mul_of_dvd_right
    (dvd_pow_self _ (by decide : 2 ≠ 0)) _),by rw [hh]; exact Nat.mul_dvd_mul hdo (dvd_refl _)⟩
  apply Nat.Coprime.coprime_dvd_right
    (dvd_mul_of_dvd_right (dvd_pow_self x (by decide : 2 ≠ 0)) (a i))
  apply Nat.coprime_iff_gcd_eq_one.mpr
  have hm := Nat.gcd_dvd_left (a (i+1)) (a i*x^2)
  have hm' := Nat.gcd_dvd_right (a (i+1)) (a i*x^2)
  have h₁ := dvd_mul_of_dvd_right hm (d i+d (i+1))
  rw [← hh,← Nat.dvd_add_iff_right hm'] at h₁
  have hhf : (a (i+1)).gcd (a i*x^2) ∣ (a (i+1)).gcd (a (i+2)*y^2) := Nat.dvd_gcd hm h₁
  have hr : (a (i+1)).gcd (a (i+2)*y^2) = 1 := hc'.gcd_eq_one
  rw [hr] at hhf
  exact Nat.eq_one_of_dvd_one hhf

def sign (a : ℕ → ℕ) (i : ℕ) := jacobiSym ((a (i+1)/2 : ℕ) : ℤ) (a i)

omit sqg in
lemma num_parity (i : ℕ) : a i % 2 + a (i+1) % 2 = 1 := by
  have hh := h.parity i
  unfold T at hh
  rw [Nat.mul_mod,Nat.odd_iff.mp (h.odd_cost _),Nat.mul_mod (cost g (i+1)),
    Nat.odd_iff.mp (h.odd_cost _)] at hh
  simpa using hh

lemma num_neg {i : ℕ} (ho : Odd (a i)) : Odd (a (i+2)) ∧ (a (i+2) + a i)%4 = 0 := by
  obtain ⟨x,y,hx,hy,_,_,hd⟩ := h.square_pair sqg i
  have he : 2 ∣ a (i+1) := by have := Nat.odd_iff.mp ho; have := h.num_parity i; omega
  have h₄ : 4 ∣ 2*a (i+1) := Nat.mul_dvd_mul (dvd_refl 2) he
  have hs (v : ℕ) (hv : Odd v) : v^2%4 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.odd_iff.mp hv
    rcases (show v%4 = 1 ∨ v%4 = 3 by omega) with e|e <;> rw [e]
  have hh := Nat.mod_eq_zero_of_dvd (h₄.trans hd)
  rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod (a (i+2)),hs x hx,hs y hy,mul_one,mul_one] at hh
  rw [Nat.odd_iff] at *
  omega

lemma transport {i : ℕ} (ho : Odd (a i)) :
    sign a (i+2) = jacobiSym (-1) (a (i+2)) * sign a i := by
  have hc := (h.num_neg sqg ho).1
  have he : 2*(a (i+1)/2) = a (i+1) := by
    have := Nat.odd_iff.mp ho
    have := h.num_parity i
    omega
  have hf : 2*(a (i+2+1)/2) = a (i+2+1) := by
    have := Nat.odd_iff.mp hc
    have := h.num_parity (i+2)
    omega
  obtain ⟨x,y,hx,hy,hcx,hcy,hd⟩ := h.square_pair sqg i
  have h₁ : a (i+1)/2 ∣ a (i+1) := ⟨2,by rw [mul_comm,he]⟩
  have h₂ : 4*(a (i+1)/2) ∣ a i*x^2+a (i+2)*y^2 := by
    rw [show 4*(a (i+1)/2) = 2*a (i+1) by omega]
    exact hd
  have hj := even_middle (show 0 < a (i+1)/2 by have := h.two (i+1); omega)
    ho hc hx hy (hcx.coprime_dvd_left h₁) (hcy.coprime_dvd_left h₁) h₂
  obtain ⟨s,t,_,_,hs,ht,hh⟩ := h.square_pair sqg (i+1)
  have h₃ : a (i+2) ∣ a (i+1)/2*s^2+a (i+2+1)/2*t^2 := by
    apply (mul_dvd_mul_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    rw [mul_add,← mul_assoc,he,← mul_assoc 2,hf]
    exact hh
  unfold sign
  rw [← hj]
  exact odd_middle hc hs ht h₃

lemma flip {i : ℕ} (ho : Odd (a i)) : sign a (i+4) = - sign a i := by
  obtain ⟨hc,h₁⟩ := h.num_neg sqg ho
  obtain ⟨hd,h₂⟩ := h.num_neg sqg hc
  rw [show i+4 = i+2+2 by rfl,h.transport sqg hc,h.transport sqg ho,
    jacobiSym.at_neg_one hd,jacobiSym.at_neg_one hc]
  have := Nat.odd_iff.mp hc
  rcases (show a (i+2)%4 = 1 ∨ a (i+2)%4 = 3 by omega) with e|e
  · rw [ZMod.χ₄_nat_one_mod_four e,
        ZMod.χ₄_nat_three_mod_four (show a (i+2+2)%4=3 by omega)]
    ring
  · rw [ZMod.χ₄_nat_three_mod_four e,
        ZMod.χ₄_nat_one_mod_four (show a (i+2+2)%4=1 by omega)]
    ring


lemma num_phase {i : ℕ} (ho : Odd (a i)) (k : ℕ) :
    Odd (a (i+2*k)) ∧ a (i+2*k) % 4 =
      if k%2=0 then a i%4 else 4 - a i%4 := by
  have := Nat.odd_iff.mp ho
  induction k with
  | zero => simp [ho]
  | succ k ih =>
    rw [show i+2*k.succ=i+2*k+2 by omega]
    obtain ⟨h₁,h₂⟩ := h.num_neg sqg ih.1
    refine ⟨h₁,?_⟩
    have h₃ := ih.2
    split_ifs at * <;> omega

lemma sign_phase {i : ℕ} (ho : Odd (a i)) (k : ℕ) :
    sign a (i+4*k) = if k%2=0 then sign a i else -sign a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc : Odd (a (i+4*k)) := by
      rw [show 4*k=2*(2*k) by omega]
      exact (h.num_phase sqg ho _).1
    rw [show i+4*k.succ=i+4*k+4 by omega,h.flip sqg hc,ih]
    split_ifs <;> omega

/-- On a path with square cancellations, every repeated odd-to-even pair
of reduced numerators has return time divisible by eight. -/
theorem edge_return {i k : ℕ} (ho : Odd (a i))
    (ha : a (i+k) = a i) (hb : a (i+k+1) = a (i+1)) : 8 ∣ k := by
  have ht (n : ℕ) : T a g n % 2 = a n % 2 := by
    rw [T,Nat.mul_mod,Nat.odd_iff.mp (h.odd_cost n),one_mul,Nat.mod_mod]
  have hk : 2 ∣ k := by
    have hh := h.parity_shift i k
    rw [ht,ha] at hh
    have := ht i
    omega
  obtain ⟨m,rfl⟩ := hk
  have hm : 2 ∣ m := by
    have hh := (h.num_phase sqg ho m).2
    have := Nat.odd_iff.mp ho
    rw [ha] at hh
    split_ifs at hh <;> omega
  obtain ⟨q,rfl⟩ := hm
  rw [show 2*(2*q) = 4*q by omega] at ha hb ⊢
  have hs : sign a (i+4*q) = sign a i := by unfold sign; rw [ha,hb]
  have hc := (h.step i).reduced.coprime_dvd_right (dvd_mul_left _ (g i))
  have ht' : a (i+1)/2 ∣ a (i+1) := by
    refine ⟨2,?_⟩
    have := h.num_parity i
    have := Nat.odd_iff.mp ho
    omega
  have hz : Int.gcd ((a (i+1)/2 : ℕ) : ℤ) (a i) = 1 := by
    simpa only [Int.gcd,Int.natAbs_natCast] using (hc.coprime_dvd_right ht').symm.gcd_eq_one
  have hj : sign a i = 1 ∨ sign a i = -1 := jacobiSym.eq_one_or_neg_one hz
  rw [h.sign_phase sqg ho q] at hs
  split_ifs at hs <;> omega

/-- This applies already to the period of the numerator alone. -/
theorem square_period {n k : ℕ} (ep : ∀ i ≥ n, a (i+k) = a i) : 8 ∣ k := by
  have ho : ∃ i ≥ n, Odd (a i) := by
    by_cases hn : Odd (a n)
    · exact ⟨n,le_rfl,hn⟩
    · exact ⟨n+1,by omega,by rw [Nat.odd_iff] at *; have := h.num_parity n; omega⟩
  obtain ⟨i,hi,ho⟩ := ho
  exact h.edge_return sqg ho (ep i hi) (by rw [show i+k+1=i+1+k by omega,ep _ (by omega)])

end OddAudit.Trace

#print axioms OddAudit.Trace.transport
#print axioms OddAudit.Trace.flip
#print axioms OddAudit.Trace.edge_return
#print axioms OddAudit.Trace.square_period
