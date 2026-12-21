import JetFilter

/-!
# Cofinal integral returns and the exact derivative test

An arbitrary start can have common factors with its first letter. The
initial unit check is automatic for an odd start on the original word.
-/
namespace OddGreedy.PowerTest.Jets
open Box42 Returns Finset
noncomputable section
set_option maxHeartbeats 1800000

variable {r z : ℕ} {b : ℕ → ℕ}

lemma half_dvd (c : ℕ) : half c ∣ c := ⟨dyad c,by rw [mul_comm,(split_c c).1]⟩

lemma half_units (hl : Law r b) (hc : (b 0).Coprime (cycle r 0))
    (hh : ∀ i, (b i).Coprime (half (cycle r (i+1)))) (n : ℕ) :
    (b n).Coprime (half (cycle r n)) := by
  cases n with
  | zero => exact hc.of_dvd_right (half_dvd _)
  | succ i =>
    have ht := (hh i).mul_left ((Nat.add_coprime_iff_left (half_dvd _)).mpr (hh i))
    rw [← hl i] at ht
    exact (Nat.coprime_mul_iff_left.mp ht).2

/-- On integral returns, evenness cannot be lost at a letter with just
one factor of 2. At a deeper letter it is excluded by the retained slope. -/
lemma stay_even (hr : r < 5) (hl : Law r b) (ho : Odd (b 0))
    (hu : ∀ i, (b i).Coprime (half (cycle r i))) (i : ℕ) (hi : 2 ∣ b i) :
    2 ∣ b (i+1) := by
  by_cases ha : 2 ∣ cycle r i
  · have hd : 4 ∣ b i := by
      cases i with
      | zero => have := Nat.odd_iff.mp ho; omega
      | succ k =>
        have ht := (tables hr k).2.2.2.of_dvd_right ha
        have hx : 2 ∣ b k := by
          have he : 2 ∣ b k * (b k + cycle r (k+1)) := by rw [← hl]; exact dvd_mul_of_dvd_right hi _
          rcases Nat.prime_two.dvd_mul.mp he with h|h
          · exact h
          exact (Nat.dvd_add_iff_left ha).mpr h
        apply (ht.symm.pow_left 2).dvd_of_dvd_mul_left
        rw [hl]
        exact Nat.mul_dvd_mul hx (dvd_add hx ha)
    have he : cycle r i = 2 * half (cycle r i) := by
      have ht := (split_c (cycle r i)).1
      rwa [dyad,if_pos (Nat.mod_eq_zero_of_dvd ha),eq_comm] at ht
    apply ((hu i).of_dvd_left hi).dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
    rw [← mul_assoc,← he,hl]
    exact dvd_mul_of_dvd_left hd _
  · apply (Nat.prime_two.coprime_iff_not_dvd.mpr ha).dvd_of_dvd_mul_left
    rw [hl]
    exact dvd_mul_of_dvd_left hi _

lemma odd_all (hr : r < 5) (hl : Law r b) (ho : Odd (b 0))
    (hu : ∀ i, (b i).Coprime (half (cycle r i))) (i : ℕ) : Odd (b i) := by
  have ht : ∃ k : Fin 8, 2 ∣ half (cycle r k) := by interval_cases r <;> decide +kernel
  obtain ⟨k,hk⟩ := ht
  apply Nat.coprime_two_right.mp
  apply Nat.Coprime.symm
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro he
  have hp (j) (hj : i ≤ j) : 2 ∣ b j := by
    induction j,hj using Nat.le_induction with
    | base => exact he
    | succ j _ ih => exact stay_even hr hl ho hu j ih
  have h := hu (8*i+k.val)
  rw [Box42.phase] at h
  exact absurd (Nat.eq_one_of_dvd_coprimes h (hp _ (by omega)) hk) (by decide)

lemma to_path (hr : r < 5) (hl : Law r b) (hz : peak r < b 0) (ho : Odd (b 0))
    (hc : (b 0).Coprime (cycle r 0))
    (hh : ∀ i, (kept r b i).Coprime (rate r)) : Path (cycle r) b := by
  have hu := half_units hl hc (fun i => ((kept_iff hr b i).mp (hh i)).2)
  have hodd := odd_all hr hl ho hu
  have hp (i : ℕ) : peak r < b i := by
    induction i with
    | zero => exact hz
    | succ i ih =>
      apply ih.trans
      apply Nat.lt_of_mul_lt_mul_left _ (a := cycle r i)
      rw [hl,mul_comm (cycle r i)]
      exact Nat.mul_lt_mul_of_pos_left (((properties r hr).2.1 i).trans_lt
        (ih.trans_le (Nat.le_add_right _ _))) (hodd i).pos
  refine ⟨fun i => ((properties r hr).2.1 i).trans_lt (hp i),hodd,fun i => ?_,hl⟩
  have hd : dyad (cycle r i) ∣ 2 := ⟨_,(split_c _).2.1.symm⟩
  have hm := ((Nat.coprime_two_right.mpr (hodd i)).of_dvd_right hd).mul_right (hu i)
  rw [(split_c _).1] at hm
  exact hm.symm.dvd_of_dvd_mul_left ⟨_,(hl i).symm⟩

def Legal (r z : ℕ) := ∃ b, b 0 = z ∧ Path (cycle r) b

/-- A test computed entirely from the start, the rational iterates
and their slopes. No existential orbit occurs on this side. -/
def ReturnsWithJet (r z : ℕ) :=
  ∀ N, ∃ j ≥ N, (value r (8*j) z).den = 1 ∧
    (tangent r (8*j) z / loss r (digits r z) j).den = rate r ^ j

lemma digits_eq (hr : r < 5) (h : Path (cycle r) b) : digits r (b 0) = b := by
  funext n
  simp [digits,orbit hr rfl h.law]

theorem path_jet (hr : r < 5) (h : Path (cycle r) b) (j : ℕ) :
    (value r (8*j) (b 0)).den = 1 ∧
    (tangent r (8*j) (b 0) / loss r (digits r (b 0)) j).den = rate r ^ j := by
  have he := orbit hr rfl h.law
  refine ⟨by rw [he,Rat.den_natCast],?_⟩
  rw [digits_eq hr h]
  cases j with
  | zero => simp [loss,tangent,B]
  | succ j => exact (adjusted_iff hr he (Nat.succ_pos _)).mpr (fun i _ => kept_unit hr h i)

theorem legal_iff (hr : r < 5) (hz : peak r < z) :
    Legal r z ↔ Odd z ∧ z.Coprime (cycle r 0) ∧ ReturnsWithJet r z := by
  constructor
  · rintro ⟨b,rfl,h⟩
    exact ⟨h.odd 0,pathLocal hr h 0,fun N => ⟨N,le_rfl,path_jet hr h N⟩⟩
  rintro ⟨ho,hc,h⟩
  have he := integral (z := z) hr (fun N => by obtain ⟨j,hj,hv,_⟩ := h N; exact ⟨j,hj,hv⟩)
  obtain ⟨h₀,hl⟩ := recovered hr he
  refine ⟨_,h₀,to_path hr hl (by rwa [h₀]) (by rwa [h₀]) (by rwa [h₀]) ?_⟩
  intro i
  obtain ⟨j,hj,_,hd⟩ := h (i+1)
  exact (adjusted_iff hr he (by omega : 0 < j)).mp hd i (by omega)

/-- Proposition 1, derivative criterion with the literal reduced
denominator and no adjustment on (8,11,16,13,16,11,8,13). -/
theorem proposition_one (hz : 16 < z) (ho : Odd z) :
    Legal 0 z ↔ ∀ N, ∃ j ≥ N, (value 0 (8*j) z).den = 1 ∧
      (tangent 0 (8*j) z).den = (2^10 * 11^2 * 13^2)^j := by
  have hc : z.Coprime (cycle 0 0) :=
    (Nat.coprime_two_right.mpr ho).pow_right 3
  rw [legal_iff (by decide) hz,and_iff_right ho,and_iff_right hc]
  simp only [ReturnsWithJet,loss_zero,Nat.cast_one,div_one,
    show rate 0 = 2^10 * 11^2 * 13^2 by decide +kernel]

theorem test_legal (hr : r < 5) {t : ℝ} (ht : Test (cycle r) t) :
    Legal r (witness (cycle r) t 0) :=
  ⟨_,rfl,(test_data (properties r hr).1 ht).chain.path (properties r hr).1⟩

/-- Even a small legal start produces a passing parameter on this very
word. Take a large shift by a whole number of returns. -/
theorem legal_has_test (hr : r < 5) (h : Legal r z) : ∃ t, Test (cycle r) t := by
  obtain ⟨b,_,hb⟩ := h
  have ha := (properties r hr).1
  obtain ⟨m,hm,he⟩ := hb.enter ha
  have hh := hb.shift ha hm he
  simp only [Box42.phase] at hh
  obtain ⟨t,ht⟩ := hh.hits ha
  exact ⟨t,(test_iff ha).mpr ht⟩

end
end OddGreedy.PowerTest.Jets
