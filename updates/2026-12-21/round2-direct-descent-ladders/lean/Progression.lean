import Orbit

/-! A divisibility potential for all raw words. -/
namespace OddGreedy.Descent
open OddGreedy.PowerTest

def weight (j a b : ℕ) := Nat.gcd b (j*a)
def potential (j a b : ℕ) := j*j - weight j a b

/-- Each common factor of the label and the test modulus is paid in full. -/
theorem weight_gain {a b c d j : ℕ} (h : a*d = b+c) :
    weight j a b * Nat.gcd j d ∣ weight j c (b*d) := by
  have hw : weight j a b ∣ b := Nat.gcd_dvd_left _ _
  have hv : weight j a b ∣ j*a := Nat.gcd_dvd_right _ _
  apply Nat.dvd_gcd (mul_dvd_mul hw (Nat.gcd_dvd_right _ _))
  have hh : weight j a b * Nat.gcd j d ∣ j*b := by
    rw [mul_comm j]
    exact mul_dvd_mul hw (Nat.gcd_dvd_left _ _)
  apply (Nat.dvd_add_iff_right hh).mpr
  rw [← mul_add, ← h, ← mul_assoc]
  exact mul_dvd_mul hv (Nat.gcd_dvd_right _ _)

theorem strict_descent {a b c d j : ℕ} (hj : 0 < j) (hb : 0 < b)
    (h : a*d = b+c) (hu : ¬ j.Coprime d) (hs : weight j c (b*d) ∣ j*j) :
    potential j c (b*d) < potential j a b := by
  have hn : 1 < Nat.gcd j d := by
    have := Nat.gcd_pos_of_pos_left d hj
    rw [Nat.coprime_iff_gcd_eq_one] at hu
    omega
  have hw : 0 < weight j a b := Nat.gcd_pos_of_pos_left _ hb
  have hq : 0 < weight j c (b*d) := Nat.pos_of_dvd_of_pos hs (by positivity)
  have hk := Nat.le_of_dvd hq (weight_gain (j := j) h)
  have hg := Nat.mul_lt_mul_of_pos_left hn hw
  have he := Nat.le_of_dvd (by positivity) hs
  unfold potential
  omega

variable {a b : ℕ → ℕ}

theorem weight_persists (ha : Word a) (hp : PowerTest.Path a b) (j : ℕ)
    {i k : ℕ} (hik : i ≤ k) : weight j (a i) (b i) ∣ weight j (a k) (b k) := by
  induction k, hik using Nat.le_induction with
  | base => exact dvd_refl _
  | succ k _ ih =>
    obtain ⟨d, _, _, h, he⟩ := hp.label ha k
    rw [he]
    exact ih.trans ((dvd_mul_right _ _).trans (weight_gain h))

/-- Failure of both exits would make a natural number descend at each step. -/
theorem escape (ha : Word a) (hp : PowerTest.Path a b) {j : ℕ} (hj : 0 < j) :
    ∃ i ≤ potential j (a 0) (b 0) + 1,
      (¬ weight j (a i) (b i) ∣ j*j) ∨
      ∃ d > 1, d ∣ b i ∧ j.Coprime d := by
  by_contra! hn
  let p := fun i => potential j (a i) (b i)
  have hsum (i : ℕ) (hi : i ≤ p 0 + 1) : p i + i ≤ p 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨d, _, hd, h, he⟩ := hp.label ha i
      obtain ⟨hv,hu⟩ := hn (i+1) hi
      rw [he] at hv hu
      have ht : p (i+1) < p i := by
        dsimp [p]
        rw [he]
        exact strict_descent hj (hp.odd i).pos h (hu d (by omega) (dvd_mul_left _ _)) hv
      have := ih (by omega)
      omega
  have := hsum (p 0 + 1) le_rfl
  omega

def ProgressionFree (a : ℕ → ℕ) : Prop :=
  ∀ u j : ℕ, 0 < j → ¬∀ n : ℕ, ∃ i, a i = u + n*j

theorem progression_free (ha : Word a) (hp : PowerTest.Path a b) : ProgressionFree a := by
  intro u j hj hall
  have tail (i : ℕ) : ∃ n : ℕ, ∀ m ≥ n, ∃ k ≥ i, a k = u + m*j := by
    refine ⟨(Finset.range i).sup a + 1, fun m hm => ?_⟩
    obtain ⟨k,hk⟩ := hall m
    refine ⟨k,?_,hk⟩
    by_contra! hki
    have ht := Finset.le_sup (f := a) (Finset.mem_range.mpr hki)
    have := Nat.mul_le_mul_left m hj
    omega
  have necessary (i : ℕ) : weight j (a i) (b i) ∣ j*j := by
    obtain ⟨n,hn⟩ := tail i
    obtain ⟨k,hi,he⟩ := hn n le_rfl
    obtain ⟨l,hil,hel⟩ := hn (n+1) (by omega)
    have h1 : weight j (a i) (b i) ∣ j*a k :=
      (weight_persists ha hp j hi).trans (Nat.gcd_dvd_right _ _)
    have h2 : weight j (a i) (b i) ∣ j*a l :=
      (weight_persists ha hp j hil).trans (Nat.gcd_dvd_right _ _)
    rw [show a l = a k + j by rw [he,hel]; ring, mul_add] at h2
    exact (Nat.dvd_add_iff_right h1).mpr h2
  obtain ⟨i,_,h⟩ := escape ha hp hj
  obtain ⟨d,hd,hdb,hco⟩ := h.resolve_left (not_not.mpr (necessary i))
  obtain ⟨n,hn⟩ := tail i
  let z := Nat.chineseRemainder hco u 0
  let x := z.val + j*(d*(u+n))
  have hx : x ≡ u [MOD j] := by
    dsimp [x]
    rw [mul_comm j, Nat.add_mul_modulus_modEq_iff]
    exact z.prop.1
  have hx' : d ∣ x := dvd_add (Nat.modEq_zero_iff_dvd.mp z.prop.2)
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hu : u + n*j ≤ x := by
    dsimp [x]
    have h1 := Nat.mul_le_mul_right (u+n) (show 1 ≤ d by omega)
    have h2 := Nat.mul_le_mul_left j h1
    have h3 := Nat.mul_le_mul_right u hj
    rw [one_mul, mul_add j u n, mul_comm j n] at h2
    omega
  obtain ⟨m,hm⟩ := (Nat.modEq_iff_dvd' (by omega : u ≤ x)).mp hx.symm
  have hxm : x = u + m*j := by rw [mul_comm m]; omega
  have hnm : n ≤ m := le_of_mul_le_mul_right (by omega : n*j ≤ m*j) hj
  obtain ⟨k,hik,hk⟩ := hn m hnm
  have hd' : d ∣ b k := by
    clear hk
    induction k, hik using Nat.le_induction with
    | base => exact hdb
    | succ k _ ih =>
      obtain ⟨_, _, _, _, hh⟩ := hp.label ha k
      rw [hh]
      exact dvd_mul_of_dvd_left ih _
  have hw : d ∣ weight j (a k) (b k) := Nat.dvd_gcd hd'
    (dvd_mul_of_dvd_right (by rwa [hk, ← hxm]) _)
  have := (hco.symm.mul_right hco.symm).eq_one_of_dvd (hw.trans (necessary k))
  omega

theorem hits_progression_free {t} (ha : Word a) (ht : Hits a t) : ProgressionFree a := by
  obtain ⟨_, hc⟩ := ht.chain ha
  exact progression_free ha (hc.path ha)

theorem erdos_282_iff_progression_free :
    (type_of% @Erdos282.erdos_282) ↔
      ∀ a, Word a → ProgressionFree a → ∀ t, ¬ Hits a t := by
  rw [unrestricted]
  exact ⟨fun h a ha _ => h a ha,
    fun h a ha t ht => h a ha (hits_progression_free ha ht) t ht⟩

end OddGreedy.Descent
