import Measures

/-!
# Simultaneous real approximation of the wave and its derivatives

At x = t^(2^n) the wave k steps ahead is x^(2^k)/S. Its actual
derivatives with respect to x give two more, distinct monomials. For
k ≥ 2 a nontrivial linear combination with 1 never vanishes. The
exponent is independent of the symbol word, the passing parameter and
the location of the window, for bounded initial symbol of the window.
-/
namespace OddGreedy.PowerTest.Windows
open Polynomial Box42
noncomputable section
set_option maxHeartbeats 2200000

def FourSmall (x : ℝ) (a b c d : ℤ) :=
  |(a:ℝ)| ≤ x ∧ |(b:ℝ)| ≤ x ∧ |(c:ℝ)| ≤ x ∧ |(d:ℝ)| ≤ x

def NontrivialForm (a b c d : ℤ) := a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0

def sparse (m : ℕ) (a b c d : ℤ) : ℤ[X] :=
  C a * X^(m+3) + C b * X^(m+2) + C c * X^(m+1) + C d

lemma sparse_data {H : ℝ} {a b c d : ℤ} (m : ℕ) (hp : 0 ≤ H)
    (h : FourSmall H a b c d) (hne : NontrivialForm a b c d) :
    sparse m a b c d ≠ 0 ∧ (sparse m a b c d).natDegree ≤ m+3 ∧
    heightAtMost (sparse m a b c d) H := by
  have hc (i : ℕ) : (sparse m a b c d).coeff i =
      if i = m+3 then a else if i = m+2 then b else if i = m+1 then c else if i = 0 then d else 0 := by
    simp only [sparse,coeff_add,coeff_C_mul_X_pow,coeff_C]
    split_ifs <;> omega
  refine ⟨?_,?_,?_⟩
  · intro he
    have hv (i) := hc i
    rw [he] at hv
    rcases hne with ha|hb|hc'|hd
    · exact ha (by simpa using (hv (m+3)).symm)
    · exact hb (by simpa using (hv (m+2)).symm)
    · exact hc' (by simpa using (hv (m+1)).symm)
    · exact hd (by simpa using (hv 0).symm)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [hc]
    split_ifs <;> omega
  · intro i
    obtain ⟨h₀,h₁,h₂,h₃⟩ := h
    rw [hc]
    split_ifs <;> first | assumption | simpa

def realForm (a b c d : ℤ) (f : ℝ → ℝ) (x : ℝ) :=
  a*f x + b*deriv f x + c*deriv (deriv f) x + d

def liftForm (m S : ℕ) (a b c d : ℤ) :=
  sparse m a (b*(m+3)) (c*(m+3)*(m+2)) (d*S)

lemma lift_eval (m S : ℕ) (a b c d : ℤ) (x : ℝ) (hs : 0 < S) :
    aeval x (liftForm m S a b c d) =
    realForm a b c d (fun y => y^(m+3)/S) x * S := by
  have h₁ : deriv (fun y : ℝ => y^(m+3)/S) = fun y => ((m+3:ℝ) * y^(m+2))/S := by
    funext y
    rw [deriv_div_const,deriv_pow_field]
    push_cast
    rfl
  have h₂ : deriv (fun y : ℝ => ((m+3:ℝ) * y^(m+2))/S) x =
      ((m+3:ℝ) * ((m+2:ℝ)*x^(m+1)))/S := by
    rw [deriv_div_const,deriv_const_mul_field,deriv_pow_field]
    push_cast
    rfl
  rw [realForm,h₁,h₂]
  simp only [liftForm,sparse,map_add,map_mul,map_pow,aeval_X,aeval_C]
  have hi (z : ℤ) : algebraMap ℤ ℝ z = (z:ℝ) := rfl
  simp only [hi]
  push_cast
  field_simp

lemma lift_data {m S : ℕ} {a b c d : ℤ} {x : ℝ} (hx : 2 ≤ x) (hs : 0 < S)
    (hu : (S:ℝ) ≤ x^(m+3)) {L : ℕ} (h : FourSmall (x^L) a b c d)
    (hne : NontrivialForm a b c d) :
    liftForm m S a b c d ≠ 0 ∧ (liftForm m S a b c d).natDegree ≤ m+3 ∧
      heightAtMost (liftForm m S a b c d) (x^(L+2*(m+3))) := by
  have hx' : 1 ≤ x := by linarith
  have hm : (m+3:ℝ) ≤ x^(m+3) :=
    (show (m+3:ℝ) ≤ 2^(m+3) by exact_mod_cast (Nat.lt_two_pow_self (n := m+3)).le).trans
      (pow_le_pow_left₀ (by norm_num) hx _)
  have hh : 1 ≤ x^(m+3) := one_le_pow₀ hx'
  apply sparse_data _ (by positivity)
  · obtain ⟨ha,hb,hc,hd⟩ := h
    rw [show L+2*(m+3) = L+(m+3)+(m+3) by omega,pow_add,pow_add]
    have he : x^L * x^(m+3) ≤ x^L * x^(m+3) * x^(m+3) :=
      le_mul_of_one_le_right (by positivity) hh
    unfold FourSmall
    push_cast
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ m+3),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ m+2),abs_of_nonneg (by positivity : (0:ℝ) ≤ S)]
    exact ⟨(ha.trans (le_mul_of_one_le_right (by positivity) hh)).trans he,
      (mul_le_mul hb hm (by positivity) (by positivity)).trans he,
      mul_le_mul (mul_le_mul hc hm (by positivity) (by positivity)) (by linarith) (by positivity)
        (by positivity),
      (mul_le_mul hd hu (by positivity) (by positivity)).trans he⟩
  · rcases hne with ha|hb|hc|hd
    · exact .inl ha
    · exact .inr (.inl (mul_ne_zero hb (by positivity)))
    · exact .inr (.inr (.inl (mul_ne_zero (mul_ne_zero hc (by positivity)) (by positivity))))
    · exact .inr (.inr (.inr (mul_ne_zero hd (by positivity))))

def JetBound (L E : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  ∀ a b c d : ℤ, NontrivialForm a b c d → FourSmall (x^L) a b c d →
    1 < |realForm a b c d f x| * x^E

theorem real_jet_measure (K L k : ℕ) (hk : 2 ≤ k) :
    ∃ E : ℕ, ∀ w, Word w → ∀ t, Test w t → ∀ n, w n ≤ K →
      JetBound L E (shifted w n k) (t^(2^n)) := by
  obtain ⟨D,hD⟩ := polynomial_symbol K (L+2*(2^k)) (2^k)
  refine ⟨2^k+D,fun w hw t ht n hn a b c d hne h => ?_⟩
  have hdata := test_data hw ht
  have hx := (size hdata n).2.1
  have hs := hw.scale_pos (n+k)
  have hu := (size hdata (n+k)).2.2.1
  rw [pow_add,pow_mul] at hu
  obtain ⟨m,hm⟩ : ∃ m : ℕ, 2^k = m+3 := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    exact ⟨2^k-3,by omega⟩
  rw [hm] at hu
  obtain ⟨hnz,hdeg,hheight⟩ := lift_data hx hs hu h hne
  have hd := hD w hw t ht n hn _ hnz (by rwa [hm]) (by rwa [hm])
  rw [lift_eval _ _ _ _ _ _ _ hs,abs_mul,abs_of_pos (by positivity : (0:ℝ) < scale w (n+k))] at hd
  unfold shifted
  rw [pow_add _ (2^k),hm,← mul_assoc]
  exact hd.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    (pow_nonneg (pow_nonneg hdata.pos _) _))

/-- A single exponent for every length-eight window on all five words. -/
theorem cycle_jet_measure (L : ℕ) :
    ∃ E, ∀ r < 5, ∀ t, Test (cycle r) t → ∀ n,
      JetBound L E (shifted (cycle r) n 8) (t^(2^n)) := by
  obtain ⟨E,he⟩ := real_jet_measure 42 L 8 (by decide)
  exact ⟨E,fun r hr t ht n => he _ (properties r hr).1 t ht n
    (((properties r hr).2.1 _).trans (by interval_cases r <;> decide))⟩

/-- With n=0 these are derivatives in the original parameter. -/
theorem parameter_jet_measure (L k : ℕ) (hk : 2 ≤ k) :
    ∃ E, ∀ r < 5, ∀ t, Test (cycle r) t → JetBound L E (wave (cycle r) k) t := by
  obtain ⟨E,he⟩ := real_jet_measure 42 L k hk
  refine ⟨E,fun r hr t ht => ?_⟩
  have hv : shifted (cycle r) 0 k = wave (cycle r) k := by
    funext y
    simp [shifted,wave]
  simpa only [hv,pow_zero,pow_one] using
    he _ (properties r hr).1 t ht 0 (((properties r hr).2.1 _).trans
      (by interval_cases r <;> decide))

end
end OddGreedy.PowerTest.Windows
