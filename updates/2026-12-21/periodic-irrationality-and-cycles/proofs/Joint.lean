import OutsidePrimes
import Binary

/-! # Coupling the square divisor, local expansion and large outside factors -/

namespace OddGreedy.PowerTest.Returns
open Wide OddGreedy.PowerTest.Dyadic
set_option maxHeartbeats 1200000
variable {b : ℕ → ℕ} {r i j : ℕ}

lemma gain_data (hr : r < 3) :
    2 ≤ gain r ∧ gain r ∣ boundary r ∧ gain r ∣ modulus r ^ 6 := by
  interval_cases r <;> decide +kernel

lemma together (hr : r < 3) (h : Chain (cycle r) b) (hij : i < j)
    (k : ℕ) (hm : ∀ u < k, matchBlock (base r) b (i+u) (j+u)) {T : ℕ}
    (hc : T.Coprime (modulus r)) (hu : T.Coprime (point b i))
    (hd : T ∣ point b j - point b i) :
    point b i + T * (point b i ^ 2 * gain r ^ k) ≤ point b j := by
  have hp : gain r ^ k ∣ point b j - point b i := by
    cases k with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ k =>
      rw [pow_succ']
      exact (Nat.mul_dvd_mul_right (gain_data hr).2.1 _).trans ((prefix_iff hr h hij k).mp hm)
  have cop (x : ℕ) (hx : x.Coprime (modulus r)) : x.Coprime (gain r ^ k) :=
    ((hx.pow_right 6).of_dvd_right (gain_data hr).2.2).pow_right _
  have hs := ((cop _ (unit hr h (8*i))).pow_left 2).mul_dvd_of_dvd_of_dvd (square_dvd hr h hij) hp
  have ht := ((hu.pow_right 2).mul_right (cop _ hc)).mul_dvd_of_dvd_of_dvd hd hs
  have hl := increasing hr h hij
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt (increasing hr h hij)) ht
  omega

theorem test_joint (hr : r < 3) {t : ℝ} (ht : Test (cycle r) t)
    (n : ℕ) (hn : 512 ≤ n) (D : Finset ℕ) (hD : D.card ≤ n/4) :
    let b := witness (cycle r) t
    ∃ i ≤ n/2+3+n/4, ∃ T : ℕ, 1 < T ∧ (∀ p : ℕ, p.Prime → p ∣ T → n < p ∧ p ∉ D) ∧
      T.Coprime (modulus r) ∧ (∀ l, T.Coprime (b l)) ∧
      T ∣ point b n - point b i ∧ point b n^n ≤ T^(n+1) ∧
      ∃ k, (∀ u < k, matchBlock (base r) b (i+u) (n+u)) ∧ ¬matchBlock (base r) b (i+k) (n+k) ∧
        ¬boundary r * gain r^k ∣ point b n - point b i ∧
        point b i + T * (point b i ^ 2 * gain r^k) ≤ point b n := by
  classical
  let b := witness (cycle r) t
  have h : Chain (cycle r) b := (test_data (properties r hr).1 ht).chain
  obtain ⟨i,hi,T,hT,hp,hc,hu,hd,hg⟩ := wide_factor hr h n hn D hD
  have hij : i < n := by omega
  refine ⟨i,hi,T,hT,hp,hc,hu,hd,hg,?_⟩
  have hex : ∃ k, ¬ matchBlock (base r) b (i+k) (n+k) := by
    by_contra! hall
    let m := point b n
    have hl := together hr h hij m (fun u _ => hall u) hc (hu _) hd
    have hf := (Nat.lt_two_pow_self (n := m)).trans_le (Nat.pow_le_pow_left (gain_data hr).1 _)
    have h₁ := Nat.le_mul_of_pos_left (gain r^m) (pow_pos (show 0 < point b i from (h.adm _).2.1.pos) 2)
    have h₂ := Nat.le_mul_of_pos_left (point b i^2*gain r^m) (show 0 < T by omega)
    omega
  have hm (u) (hu : u < Nat.find hex) := not_not.mp (Nat.find_min hex hu)
  refine ⟨_,hm,Nat.find_spec hex,?_,together hr h hij _ hm hc (hu _) hd⟩
  exact fun hv => Nat.find_spec hex ((prefix_iff hr h hij _).mpr hv _ (by omega))

end OddGreedy.PowerTest.Returns
