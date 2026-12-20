import IntersectionDecode

/-!
# The period is a multiple of eight

The common factor of consecutive symbols in a periodic PowerTest path is
constant. After division, two adjacent square conditions transport a
Jacobi symbol. Its sign reverses every four steps.
-/

namespace OddGreedy.PowerTest
namespace Period
variable {a b : ℕ → ℕ} {p : ℕ}

structure Wheel (u : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < u i
  cop : ∀ i, (u i).Coprime (u (i+1))
  alt : ∀ i, (u i + u (i+1)) % 2 = 1
  sq : ∀ i, ∃ d : ℕ, Odd d ∧ 2*u (i+1) ∣ u i*d^2 + u (i+2)

theorem normalize (ha : Word a) (hb : Path a b) (hp : 0 < p)
    (per : ∀ i, a (i+p) = a i) :
    ∃ u, Wheel u ∧ ∀ i, u (i+p) = u i := by
  let f i := Nat.gcd (a i) (a (i+1))
  have pos (i) : 0 < f i := Nat.gcd_pos_of_pos_left _ (ha.pos i)
  have div (i) : f i ∣ b i := by
    apply (Nat.dvd_add_iff_left (Nat.gcd_dvd_right (a i) _)).mpr
    exact (Nat.gcd_dvd_left _ _).trans (hb.div i)
  have inc (i) : f i ∣ f (i+1) := by
    obtain ⟨d,_,_,_,hd⟩ := hb.label ha i
    obtain ⟨e,_,_,he,_⟩ := hb.label ha (i+1)
    have h := Nat.gcd_dvd_right (a i) (a (i+1))
    apply Nat.dvd_gcd h
    apply (Nat.dvd_add_iff_right (hd ▸ dvd_mul_of_dvd_left (div i) d : f i ∣ b (i+1))).mpr
    rw [← he]
    exact dvd_mul_of_dvd_left h _
  have mon : Monotone f := monotone_nat_of_le_succ (fun i => Nat.le_of_dvd (pos _) (inc i))
  have eq (i) : f i = f 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e : f (i+p) = f i := by
        unfold f
        rw [per,show i+p+1 = i+1+p by omega,per]
      exact (le_antisymm ((mon (show i+1 ≤ i+p by omega)).trans e.le)
        (mon (Nat.le_succ _))).trans ih
  let G := f 0
  have g : 0 < G := pos 0
  have fact (i) : G ∣ a i := by
    change f 0 ∣ _
    rw [← eq i]
    exact Nat.gcd_dvd_left _ _
  choose u hu using fact
  have go : Odd G := (hb.odd 0).of_dvd_nat (div 0)
  refine ⟨u, ⟨fun i => Nat.pos_of_mul_pos_left (hu i ▸ ha.pos i : 0 < G * u i),
    ?_, ?_, ?_⟩, fun i => Nat.mul_left_cancel g (by rw [← hu,← hu,per])⟩
  · intro i
    have e : Nat.gcd (a i) (a (i+1)) = G := eq i
    rw [hu,hu,Nat.gcd_mul_left] at e
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.mul_left_cancel g (by rw [e,mul_one]))
  · intro i
    obtain ⟨d,hd,_,he,_⟩ := hb.label ha i
    have h := congrArg (· % 2) he
    rw [hu,hu,Nat.mul_mod, Nat.odd_iff.mp hd, Nat.add_mod, Nat.odd_iff.mp (hb.odd i),
      Nat.mul_mod G, Nat.mul_mod G, Nat.odd_iff.mp go] at h
    omega
  · intro i
    obtain ⟨d,hd,_,he,he'⟩ := hb.label ha i
    obtain ⟨e,he₂,_,he'',_⟩ := hb.label ha (i+1)
    have h : a i*d^2 + a (i+2) = a (i+1)*(d+e) := by
      rw [mul_add,he'',he',pow_two,← mul_assoc,he]
      ring
    rw [hu,hu,hu, mul_assoc, ← mul_add, mul_assoc] at h
    refine ⟨d,hd,?_⟩
    rw [Nat.mul_left_cancel g h,mul_comm]
    exact Nat.mul_dvd_mul dvd_rfl (hd.add_odd he₂).two_dvd

variable {A B C D U : ℕ}

lemma character {d : ℕ} (hc : (A*C).Coprime U) (hd : U ∣ A*d^2+C) :
    jacobiSym (-((A*C : ℕ) : ℤ)) U = 1 := by
  have h : Int.gcd (-((A*C : ℕ) : ℤ)) U = 1 := by simpa only [Int.gcd,Int.natAbs_neg,Int.natAbs_natCast] using hc.gcd_eq_one
  rcases jacobiSym.eq_one_or_neg_one h with he|he
  · exact he
  obtain ⟨q,hq,hqu,hn⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one he
  exfalso
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hn
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr (hqu.trans hd)
  refine ⟨(A : ZMod q)*d,?_⟩
  push_cast at hz ⊢
  linear_combination -(A : ZMod q) * hz

def sign (A B : ℕ) := jacobiSym ((2:ℤ)*B) A

lemma sign_sq (ho : Odd A) (hc : A.Coprime B) : sign A B ^ 2 = 1 := by
  have h := Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_two_left.mpr ho,hc.symm⟩
  apply jacobiSym.sq_one
  norm_cast

lemma odd_center (ho : Odd B) (hc : (A*C).Coprime B)
    (hs : ∃ d : ℕ, Odd d ∧ 2*B ∣ A*d^2+C) :
    sign B A = ZMod.χ₄ B * sign B C := by
  obtain ⟨d,_,hd⟩ := hs
  have e := character hc ((dvd_mul_left B 2).trans hd)
  rw [jacobiSym.neg _ ho,Nat.cast_mul,jacobiSym.mul_left] at e
  have e₂ : jacobiSym 2 B ^ 2 = 1 := by
    apply jacobiSym.sq_one
    simpa [Int.gcd] using (Nat.coprime_two_left.mpr ho).gcd_eq_one
  have h : sign B A * (ZMod.χ₄ B * sign B C) = 1 := by
    unfold sign
    rw [jacobiSym.mul_left,jacobiSym.mul_left 2]
    linear_combination (jacobiSym 2 B)^2 * e + e₂
  have ha := sign_sq ho (Nat.coprime_mul_iff_left.mp hc).1.symm
  exact mul_left_cancel₀ (show sign B A ≠ 0 by intro h'; simp [h'] at ha)
    (by rw [← pow_two,ha,h])

lemma reciprocity (hD : D % 4 = 3) (ho : Odd U)
    (h : jacobiSym (-(D : ℤ)) U = 1) : jacobiSym (U : ℤ) D = 1 := by
  have od : Odd D := by rw [Nat.odd_iff]; omega
  rw [jacobiSym.neg _ ho] at h
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with e|e
  · rwa [ZMod.χ₄_nat_one_mod_four e,one_mul,← jacobiSym.quadratic_reciprocity_one_mod_four e od] at h
  · rw [ZMod.χ₄_nat_three_mod_four e,
      jacobiSym.quadratic_reciprocity_three_mod_four hD e] at h
    omega

lemma odd_sq8 {d : ℕ} (hd : Odd d) : d^2 % 8 = 1 := by
  have := Nat.odd_iff.mp hd
  rw [Nat.pow_mod]
  rcases (show d%8=1 ∨ d%8=3 ∨ d%8=5 ∨ d%8=7 by omega) with h|h|h|h <;> rw [h]

lemma even_center (ha : Odd A) (hb : Even B) (hc : Odd C) (hp : 0 < B)
    (h : (A*C).Coprime B) (hs : ∃ d : ℕ, Odd d ∧ 2*B ∣ A*d^2+C) :
    (A+C)%4 = 0 ∧ sign A B = sign C B := by
  obtain ⟨d,od,hd⟩ := hs
  have h₄ : (A+C)%4 = 0 := by
    have e := Nat.mod_eq_zero_of_dvd ((Nat.mul_dvd_mul (dvd_refl 2) hb.two_dvd :
      4 ∣ 2*B).trans hd)
    change (A*d^2+C)%4 = 0 at e
    rw [Nat.add_mod,Nat.mul_mod,show d^2%4 = 1 by have := odd_sq8 od; omega] at e
    omega
  have hm : A*C % 4 = 3 := by
    have := Nat.odd_iff.mp ha
    rw [Nat.mul_mod]
    rcases (show A%4 = 1 ∧ C%4 = 3 ∨ A%4 = 3 ∧ C%4 = 1 by omega) with h|h <;>
      rw [h.1,h.2]
  obtain ⟨f,U,ho,hB⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
  have hu : U ∣ B := hB ▸ dvd_mul_left U _
  have e := reciprocity hm ho (character (h.of_dvd_right hu)
    (hu.trans ((dvd_mul_left B 2).trans hd)))
  have htwo : jacobiSym 2 (A*C) ^ (f+1) = 1 := by
    by_cases ht : 4 ∣ B

    · have e₈ := Nat.mod_eq_zero_of_dvd ((Nat.mul_dvd_mul (dvd_refl 2) ht :
        8 ∣ 2*B).trans hd)
      rw [Nat.add_mod,Nat.mul_mod,odd_sq8 od] at e₈
      have h₈ : A*C % 8 = 7 := by
        have := Nat.odd_iff.mp ha
        rw [Nat.mul_mod]
        rcases (show A%8 = 1 ∨ A%8 = 3 ∨ A%8 = 5 ∨ A%8 = 7 by omega) with h|h|h|h <;>
          rw [h] at e₈ ⊢ <;> omega
      rw [jacobiSym.at_two (ha.mul hc),ZMod.χ₈_nat_eq_if_mod_eight]
      simp [h₈, Nat.odd_iff.mp (ha.mul hc)]
    · have hf : f = 1 := by
        have hi : f < 2 := by
          by_contra! hh
          exact ht ((pow_dvd_pow 2 hh).trans (hB ▸ dvd_mul_right _ _))
        have := Nat.odd_iff.mp ho
        have := Nat.even_iff.mp hb
        interval_cases f <;> simp_all
      rw [hf]
      apply jacobiSym.sq_one
      exact (Nat.coprime_two_left.mpr (ha.mul hc)).gcd_eq_one
  have he : sign A B * sign C B = 1 := by
    unfold sign
    rw [← jacobiSym.mul_right' _ ha.pos.ne' hc.pos.ne', hB, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_assoc, ← pow_succ',jacobiSym.mul_left,jacobiSym.pow_left,htwo,e,one_mul]
  have han := sign_sq ha (Nat.coprime_mul_iff_left.mp h).1
  exact ⟨h₄,mul_left_cancel₀ (show sign A B ≠ 0 by intro z; simp [z] at han)
    (by rw [← pow_two,han,he])⟩

namespace Wheel

variable {u : ℕ → ℕ}

lemma pair (h : Wheel u) (i : ℕ) :
    (u i * u (i+2)).Coprime (u (i+1)) :=
  Nat.coprime_mul_iff_left.mpr ⟨h.cop i,(h.cop (i+1)).symm⟩

lemma hop (h : Wheel u) (i : ℕ) (ha : Odd (u i)) :
    Odd (u (i+2)) ∧ (u i + u (i+2)) % 4 = 0 ∧
    sign (u i) (u (i+1)) = ZMod.χ₄ (u (i+2)) * sign (u (i+2)) (u (i+3)) := by
  have := Nat.odd_iff.mp ha
  have := h.alt i
  have : (u (i+1) + u (i+2)) % 2 = 1 := h.alt (i+1)
  have hb : Even (u (i+1)) := Nat.even_iff.mpr (by omega)
  have hc : Odd (u (i+2)) := Nat.odd_iff.mpr (by omega)
  have hh := even_center ha hb hc (h.pos _) (h.pair i) (h.sq i)
  exact ⟨hc, hh.1, hh.2.trans (odd_center hc (h.pair (i+1)) (h.sq (i+1)))⟩

lemma flip (h : Wheel u) (i : ℕ) (ha : Odd (u i)) :
    Odd (u (i+4)) ∧ u (i+4)%4 = u i%4 ∧
    sign (u i) (u (i+1)) = -sign (u (i+4)) (u (i+5)) := by
  obtain ⟨hc,hc₄,he⟩ := h.hop i ha
  obtain ⟨hd,hd₄,hf⟩ := h.hop (i+2) hc
  change (u (i+2) + u (i+4)) % 4 = 0 at hd₄
  refine ⟨hd,by omega,?_⟩
  rw [he,hf]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hc) with ht|ht
  · rw [ZMod.χ₄_nat_one_mod_four ht,
      ZMod.χ₄_nat_three_mod_four (show u (i+4) % 4 = 3 by omega),one_mul,neg_one_mul]
  · rw [ZMod.χ₄_nat_three_mod_four ht,
      ZMod.χ₄_nat_one_mod_four (show u (i+4) % 4 = 1 by omega),one_mul,neg_one_mul]

theorem eight (h : Wheel u) (per : ∀ i, u (i+p) = u i) : 8 ∣ p := by
  obtain ⟨i,hi⟩ : ∃ i, Odd (u i) := by
    have : (u 0 + u 1) % 2 = 1 := h.alt 0
    by_cases ho : Odd (u 0)
    · exact ⟨0,ho⟩
    exact ⟨1,by rw [Nat.odd_iff] at ho ⊢; omega⟩
  have par (j : ℕ) : (u (i+j)+j)%2 = 1 := by
    induction j with
    | zero => exact Nat.odd_iff.mp hi
    | succ j ih => have := h.alt (i+j); change (u (i+j+1)+(j+1))%2 = 1; omega
  have hm (k : ℕ) : Odd (u (i+4*k)) ∧ u (i+4*k)%4 = u i%4 := by
    induction k with
    | zero => exact ⟨hi,rfl⟩
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      have h' := h.flip _ ih.1
      exact ⟨h'.1,h'.2.1.trans ih.2⟩
  have pt := par p
  rw [per] at pt
  have oi := Nat.odd_iff.mp hi
  have four : 4 ∣ p := by
    by_contra hn
    obtain ⟨ho,he⟩ := hm (p/4)
    have hh := (h.hop _ ho).2.1
    rw [show i+4*(p/4)+2 = i+p by omega,per] at hh
    omega
  have st (k : ℕ) :
      sign (u (i+8*k)) (u (i+8*k+1)) = sign (u i) (u (i+1)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have ht := h.flip (i+8*k) (Nat.odd_iff.mpr (by have := par (8*k); omega))
      have hv := h.flip _ ht.1
      rw [show i+8*(k+1) = i+8*k+4+4 by omega,← ih,ht.2.2,hv.2.2,neg_neg]
  by_contra hn
  have ht := h.flip (i+8*(p/8)) (Nat.odd_iff.mpr (by have := par (8*(p/8)); omega))
  have he := ht.2.2
  rw [st,show i+8*(p/8)+4 = i+p by omega,show i+8*(p/8)+5 = i+1+p by omega,
    per,per] at he
  have hq := sign_sq hi (h.cop i)
  rw [show sign (u i) (u (i+1)) = 0 by omega] at hq
  contradiction

end Wheel
end Period

/-- Even an eventual period of a passing unreduced word is divisible by eight. -/
theorem test_period_eight {a : ℕ → ℕ} {t : ℝ} (ha : Word a) (ht : Test a t)
    {s p : ℕ} (per : ∀ i ≥ s, a (i+p) = a i) : 8 ∣ p := by
  by_cases hp : p = 0
  · simp [hp]
  obtain ⟨b,hc⟩ := Hits.chain ha ((test_iff ha).mp ht)
  have h := hc.path ha
  have hw : Word (fun i => a (s+i)) := ⟨fun i => ha.pos _, fun i => ha.gap _⟩
  have hb : Path (fun i => a (s+i)) (fun i => b (s+i)) :=
    ⟨fun i => h.proper _, fun i => h.odd _, fun i => h.div _, fun i => h.law _⟩
  obtain ⟨_,hw',he⟩ := Period.normalize hw hb (Nat.pos_of_ne_zero hp)
    (fun i => by simpa only [Nat.add_assoc] using per (s+i) (by omega))
  exact hw'.eight he

theorem no_test_of_period_not_dvd_eight {a : ℕ → ℕ} (ha : Word a)
    {p : ℕ} (hn : ¬ 8 ∣ p) (per : ∀ i, a (i+p) = a i) : ∀ t : ℝ, ¬ Test a t :=
  fun _ ht => hn (test_period_eight ha ht (s := 0) (fun i _ => per i))

end OddGreedy.PowerTest
