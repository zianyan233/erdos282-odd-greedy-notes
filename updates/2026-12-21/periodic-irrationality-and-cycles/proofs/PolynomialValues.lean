import Periodic

/-!
# A polynomial value measure

Two mean value estimates give a nearby root, or a small value of the
derivative. Iteration costs at most a factorial in coefficient height.
A Cauchy bound on the conjugates then allows the moving norm argument.
-/

namespace OddGreedy.PowerTest.Windows
open Polynomial Set NumberField IntermediateField
noncomputable section
set_option maxHeartbeats 1500000

def heightAtMost (P : ℤ[X]) (H : ℝ) := ∀ i, |(P.coeff i:ℝ)| ≤ H

lemma crossing {F : ℝ → ℝ} (hf : Continuous F) {a b : ℝ} (hab : a ≤ b)
    (h : (F a ≤ 0 ∧ 0 ≤ F b) ∨ (F b ≤ 0 ∧ 0 ≤ F a)) :
    ∃ y ∈ Icc a b, F y = 0 := by
  rcases h with h|h
  · exact intermediate_value_Icc hab hf.continuousOn h
  exact intermediate_value_Icc' hab hf.continuousOn h

lemma local_step (P : ℝ[X]) {x δ B : ℝ} (hd : 0 < δ) (hb : 0 < B)
    (hs : |P.eval x| < B*δ) :
    (∃ y, |x-y| ≤ δ ∧ P.eval y = 0) ∨
    (∃ y, |x-y| ≤ δ ∧ |P.derivative.eval y| < B) := by
  obtain ⟨l,hl,he⟩ := exists_hasDerivAt_eq_slope (fun x => P.eval x) (fun x => P.derivative.eval x)
    (show x-δ < x by linarith) P.continuous.continuousOn (fun y _ => P.hasDerivAt y)
  obtain ⟨u,hu,hf⟩ := exists_hasDerivAt_eq_slope (fun x => P.eval x) (fun x => P.derivative.eval x)
    (show x < x+δ by linarith) P.continuous.continuousOn (fun y _ => P.hasDerivAt y)
  rw [sub_sub_cancel] at he
  rw [add_sub_cancel_left] at hf
  have he' := (eq_div_iff hd.ne').mp he
  have hf' := (eq_div_iff hd.ne').mp hf
  obtain ⟨hl,hl'⟩ := hl
  obtain ⟨hu,hu'⟩ := hu
  rw [abs_lt] at hs
  by_cases hv : ∃ y, |x-y| ≤ δ ∧ |P.derivative.eval y| < B
  · exact .inr hv
  push Not at hv
  have hsame : (B ≤ P.derivative.eval l ∧ B ≤ P.derivative.eval u) ∨
      (P.derivative.eval l ≤ -B ∧ P.derivative.eval u ≤ -B) := by
    have hne : ¬ ((P.derivative.eval l ≤ 0 ∧ 0 ≤ P.derivative.eval u) ∨
        (P.derivative.eval u ≤ 0 ∧ 0 ≤ P.derivative.eval l)) := by
      intro h
      obtain ⟨y,⟨hy,hy'⟩,hz⟩ := crossing P.derivative.continuous (by linarith : l ≤ u) h
      have := hv y (by rw [abs_le]; constructor <;> linarith)
      rw [hz,abs_zero] at this
      linarith
    have h₁ := hv l (by rw [abs_le]; constructor <;> linarith)
    have h₂ := hv u (by rw [abs_le]; constructor <;> linarith)
    rcases le_abs.mp h₁ with a|a <;> rcases le_abs.mp h₂ with b|b
    · exact .inl ⟨a,b⟩
    · exact (hne (.inr ⟨by linarith,by linarith⟩)).elim
    · exact (hne (.inl ⟨by linarith,by linarith⟩)).elim
    exact .inr ⟨by linarith,by linarith⟩
  left
  have hx : (P.eval (x-δ) ≤ 0 ∧ 0 ≤ P.eval (x+δ)) ∨
      (P.eval (x+δ) ≤ 0 ∧ 0 ≤ P.eval (x-δ)) := by
    rcases hsame with ⟨a,b⟩|⟨a,b⟩
    · left
      constructor <;> linarith [mul_le_mul_of_nonneg_right a hd.le,mul_le_mul_of_nonneg_right b hd.le]
    right
    constructor <;> linarith [mul_le_mul_of_nonneg_right a hd.le,mul_le_mul_of_nonneg_right b hd.le]
  obtain ⟨y,⟨hy,hy'⟩,hz⟩ := crossing P.continuous (by linarith : x-δ ≤ x+δ) hx
  exact ⟨y,by rw [abs_le]; constructor <;> linarith,hz⟩

lemma deriv_height {P : ℤ[X]} {H : ℝ} {d : ℕ} (hh : heightAtMost P H)
    (hd : P.natDegree ≤ d) : heightAtMost P.derivative (H*d) := by
  intro i
  rw [coeff_derivative,Int.cast_mul,abs_mul]
  push_cast
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ i+1)]
  by_cases h : i+1 ≤ d
  · exact mul_le_mul (hh _) (by exact_mod_cast h) (by positivity) ((abs_nonneg _).trans (hh 0))
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i+1)]
  simp only [Int.cast_zero,abs_zero,zero_mul]
  exact mul_nonneg ((abs_nonneg _).trans (hh 0)) (by positivity)

lemma toEval (P : ℤ[X]) (x : ℝ) : aeval x P = (P.map (algebraMap ℤ ℝ)).eval x := by
  rw [eval_map,aeval_def]

lemma nearby_root {x δ H : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) (d : ℕ)
    {P : ℤ[X]} (hp : P ≠ 0) (hd : P.natDegree ≤ d) (hh : heightAtMost P H)
    (hs : |aeval x P| < δ^d) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ d ∧ heightAtMost Q (H*d.factorial) ∧
      ∃ y : ℝ, |x-y| ≤ d*δ ∧ aeval y Q = 0 := by
  induction d generalizing x P H with
  | zero =>
    have hc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    have hn : P.coeff 0 ≠ 0 := fun he => hp (hc.trans (by rw [he,map_zero]))
    rw [hc,aeval_C,pow_zero] at hs
    have hv : (1:ℝ) ≤ |(P.coeff 0:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    exact (hv.not_gt hs).elim
  | succ d ih =>
    by_cases hz : P.natDegree = 0
    · have hc := eq_C_of_natDegree_eq_zero hz
      have hn : P.coeff 0 ≠ 0 := fun he => hp (hc.trans (by rw [he,map_zero]))
      rw [hc,aeval_C] at hs
      have hv : (1:ℝ) ≤ |(P.coeff 0:ℝ)| := by exact_mod_cast Int.one_le_abs hn
      exact (hv.not_gt (hs.trans_le (pow_le_one₀ hδ.le hu))).elim
    rw [pow_succ,toEval] at hs
    rcases local_step _ hδ (pow_pos hδ _) hs with ⟨y,hy,he⟩|⟨y,hy,he⟩
    · refine ⟨P,hp,hd,fun i => (hh i).trans (le_mul_of_one_le_right
        ((abs_nonneg _).trans (hh i)) (by exact_mod_cast Nat.factorial_pos _)),y,?_,?_⟩
      · exact hy.trans (le_mul_of_one_le_left hδ.le (by exact_mod_cast Nat.succ_pos d))
      rwa [toEval]
    rw [derivative_map,← toEval] at he
    have hne : derivative P ≠ 0 := by
      intro h
      exact hz (derivative_eq_zero.mp h)
    have hdeg : (derivative P).natDegree ≤ d := (natDegree_derivative_le P).trans (by omega)
    obtain ⟨Q,hQ,hQd,hQh,z,hz',h₀⟩ := ih hne hdeg (deriv_height hh hd) he
    refine ⟨Q,hQ,by omega,?_,z,?_,h₀⟩
    · rwa [Nat.factorial_succ,Nat.cast_mul,← mul_assoc]
    exact (abs_sub_le x y z).trans ((add_le_add hy hz').trans (by push_cast; linarith))


lemma root_house {P : ℤ[X]} {H : ℝ} (hp : P ≠ 0) (hh : heightAtMost P H)
    {K : Type} [Field K] [NumberField K] (z : K) (hz : aeval z P = 0) :
    house z ≤ H+1 := by
  let Q := P.map (algebraMap ℤ ℂ)
  have hinj : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  have hq : Q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hp
  have hi : 1 ≤ ‖Q.leadingCoeff‖₊ := by
    apply NNReal.coe_le_coe.mp
    rw [NNReal.coe_one,coe_nnnorm]
    unfold Q
    rw [leadingCoeff_map_of_injective hinj]
    change 1 ≤ ‖(P.leadingCoeff:ℂ)‖
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hp)
  have hH := (abs_nonneg _).trans (hh 0)
  let R : NNReal := ⟨H,hH⟩
  have hsup : (Finset.range Q.natDegree).sup (fun i => ‖Q.coeff i‖₊) ≤ R := by
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    dsimp only [Q,R]
    rw [coe_nnnorm,coeff_map]
    change ‖(P.coeff i:ℂ)‖ ≤ H
    rw [Complex.norm_intCast]
    exact hh i
  have hc : Q.cauchyBound ≤ R+1 :=
    add_le_add_left ((div_le_self (by positivity) hi).trans hsup) _
  rw [house_eq_sup']
  change (_:ℝ) ≤ ((R+1:NNReal):ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup'_le
  intro σ _
  have he : Q.IsRoot (σ z) := by
    rw [IsRoot.def,eval_map]
    rw [aeval_def] at hz
    have hs := congrArg σ hz
    rw [hom_eval₂,map_zero] at hs
    have eq : σ.comp (algebraMap ℤ K) = algebraMap ℤ ℂ := Subsingleton.elim _ _
    rwa [eq] at hs
  exact (he.norm_lt_cauchyBound hq).le.trans hc

lemma small_of_root {P : ℤ[X]} {H y : ℝ} {d : ℕ} (hp : P ≠ 0)
    (hd : P.natDegree ≤ d) (hh : heightAtMost P H) (he : aeval y P = 0) :
    Small d (H+1) y := by
  let Q := P.map (algebraMap ℤ ℚ)
  have hq : Q ≠ 0 := (Polynomial.map_ne_zero_iff (show Function.Injective
    (algebraMap ℤ ℚ) from Int.cast_injective)).mpr hp
  have hQ : aeval y Q = 0 := by rwa [show Q = P.map (algebraMap ℤ ℚ) from rfl,aeval_map_algebraMap]
  have hi := (show IsAlgebraic ℚ y from ⟨Q,hq,hQ⟩).isIntegral
  let K := ℚ⟮y⟯
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hi
  let : NumberField K := NumberField.of_module_finite ℚ K
  let z : K := ⟨y,mem_adjoin_simple_self _ _⟩
  have hz : aeval z P = 0 := by
    apply K.val.injective
    rw [map_zero]
    rw [aeval_def]
    change K.val.toRingHom _ = 0
    rw [hom_eval₂,show K.val.toRingHom.comp (algebraMap ℤ K) = algebraMap ℤ ℝ from
      Subsingleton.elim _ _]
    exact he
  have hb : Module.finrank ℚ K ≤ d := by
    rw [IntermediateField.adjoin.finrank hi]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ y hQ) hq).trans (natDegree_map_le.trans hd)
  refine ⟨K,_,_,K.val.toRingHom,z,P.leadingCoeff.natAbs,rfl,hb,
    Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hp),?_,?_,root_house hp hh z hz⟩
  · rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact (hh P.natDegree).trans (by linarith)
  have hu := isIntegral_leadingCoeff_smul P z hz
  rw [zsmul_eq_mul] at hu
  rw [← Int.cast_natCast,Int.natCast_natAbs]
  rcases le_total 0 P.leadingCoeff with h|h
  · rwa [abs_of_nonneg h]
  rw [abs_of_nonpos h,Int.cast_neg,neg_mul]
  exact hu.neg

variable {a : ℕ → ℕ}

lemma value_of_separation {x : ℝ} {E C d : ℕ} (hx : 2 ≤ x)
    (hE : ∀ y, Small d (x^(C+d.factorial+1)) y → 1 < |x-y| * x^E)
    (P : ℤ[X]) (hne : P ≠ 0) (hd : P.natDegree ≤ d) (hh : heightAtMost P (x^C)) :
    1 < |aeval x P| * x^((E+d)*d+1) := by
  have h₀ : 0 < x := by linarith
  have h₁ : 1 ≤ x := by linarith
  have huge (j : ℕ) : (j:ℝ) ≤ x^j :=
    (show (j:ℝ) ≤ 2^j by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le).trans
      (pow_le_pow_left₀ (by norm_num) hx j)
  let δ := (x^(E+d))⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h₁)
  have hlo : δ^d ≤ |aeval x P| := by
    by_contra! bad
    obtain ⟨Q,hQ,hd',hh',y,hy,he⟩ := nearby_root hδ hu d hne hd hh bad
    have hH : x^C*d.factorial+1 ≤ x^(C+d.factorial+1) := by
      have hb := mul_le_mul_of_nonneg_left (huge d.factorial) (pow_nonneg h₀.le C)
      rw [← pow_add] at hb
      rw [pow_succ]
      nlinarith [one_le_pow₀ h₁ (n := C+d.factorial)]
    have hs := small_of_root hQ hd' (fun i => (hh' i).trans (show x^C*d.factorial ≤
      x^(C+d.factorial+1)-1 by linarith)) he
    rw [sub_add_cancel] at hs
    apply (hE y hs).not_ge
    calc
      _ ≤ (x^d*δ)*x^E := mul_le_mul_of_nonneg_right
        (hy.trans (mul_le_mul_of_nonneg_right (huge d) hδ.le)) (pow_nonneg h₀.le _)
      _ = 1 := by unfold δ; rw [pow_add]; field_simp
  have hb : 1 ≤ |aeval x P| * x^((E+d)*d) := by
    rw [pow_mul]
    unfold δ at hlo
    rw [inv_pow] at hlo
    exact (inv_le_iff_one_le_mul₀ (by positivity : 0 < (x^(E+d))^d)).mp hlo
  rw [pow_succ,← mul_assoc]
  exact lt_of_lt_of_le (by linarith : 1 < x) (le_mul_of_one_le_left h₀.le hb)

/-- At every occurrence of a bounded symbol, even on unbounded words. -/
theorem polynomial_symbol (K C d : ℕ) :
    ∃ D : ℕ, ∀ a, Word a → ∀ t, Test a t → ∀ n : ℕ, a n ≤ K →
      ∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ d → heightAtMost P ((t^(2^n))^C) →
        1 < |aeval (t^(2^n)) P| * (t^(2^n))^D := by
  obtain ⟨E,hE⟩ := bounded_symbol K (C+d.factorial+1) d
  exact ⟨(E+d)*d+1,fun a ha t ht n hn =>
    value_of_separation (C := C) (size (test_data ha ht) n).2.1 (hE a ha t ht n hn)⟩

/-- An integer polynomial value bound. The degree and coefficient
exponent are arbitrary but fixed before observing the parameter or scale. -/
theorem polynomial_measure (ha : Word a) (hp : EventuallyPeriodic a) (C d : ℕ) :
    ∃ D : ℕ, ∀ t, Test a t → ∀ n : ℕ, ∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ d →
      heightAtMost P ((t^(2^n))^C) → 1 < |aeval (t^(2^n)) P| * (t^(2^n))^D := by
  obtain ⟨E,hE⟩ := algebraic_measure ha hp (C+d.factorial+1) d
  exact ⟨(E+d)*d+1,fun t ht n =>
    value_of_separation (C := C) (size (test_data ha ht) n).2.1 (hE t ht n)⟩

end
end OddGreedy.PowerTest.Windows
