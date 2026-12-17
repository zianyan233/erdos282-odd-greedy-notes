import framework_core

/-!
# The exceptional derivative at 11

One digit is insufficient for rejecting the apparent critical branch
at phase 6. Two digits suffice. The kernel checks the critical cases
using integer arithmetic and the integrality of the odd choice.
-/

open Finset
namespace OddGreedy.Secants.Sixteen

variable {b c : ℕ → ℕ} {n : ℕ}

def inv121 (x : ℕ) := if x = 8 then 106 else if x = 13 then 28 else 53

lemma phase11 (i : ℕ) :
    (a i = 11 ↔ (i+3)%4 = 0) ∧
    (a i ≠ 11 → (a i * inv121 (a i)) % 121 = 1 ∧ Nat.Coprime 11 (a i)) := by
  have h : ∀ j < 8, (a j = 11 ↔ (j+3)%4 = 0) ∧
      (a j ≠ 11 → (a j * inv121 (a j)) % 121 = 1 ∧ Nat.Coprime 11 (a j)) := by
    intro j hj
    interval_cases j <;> decide
  have hx := h (i%8) (by omega)
  rw [show (i%8+3)%4 = (i+3)%4 by omega, show a (i%8) = a i by
    unfold a
    rw [Nat.mod_mod]] at hx
  exact hx

/-- At each 11-phase check the linear congruence, then consume one
digit. Stop after the second such phase or the prescribed horizon. -/
def check11 : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, i, m, x =>
    if a i = 11 then (x + gap i) % 11 == 0 &&
        (m == 11 || check11 k (i+1) 11 (x * (x + gap i) / 11 % 11))
    else check11 k (i+1) m (x * (x + gap i) * inv121 (a i) % m)

lemma Orbit.check11_ok (hb : Orbit b) (k i m : ℕ) (hm : m = 11 ∨ m = 121) :
    check11 k i m (b i % m) = true := by
  induction k generalizing i m with
  | zero => rfl
  | succ k ih =>
    let x := b i % m
    have hr : x ≡ b i [MOD m] := Nat.mod_modEq _ _
    have he : x * (x + gap i) ≡ a i * b (i+1) [MOD m] := by
      rw [hb.step]
      exact hr.mul (hr.add_right _)
    rw [check11]
    split
    · rename_i ha
      have hdiv := hb.div i
      rw [ha] at he hdiv
      have hv : (x + gap i) % 11 = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        exact ((hr.add_right _).dvd_iff (by rcases hm with rfl|rfl <;> decide)).mpr hdiv
      rw [Bool.and_eq_true]
      refine ⟨beq_iff_eq.mpr hv, ?_⟩
      rcases hm with rfl|rfl
      · rfl
      · have hq : x * (x + gap i) / 11 % 11 = b (i+1) % 11 := by
          unfold Nat.ModEq at he
          omega
        change (false || check11 k (i+1) 11 (x * (x + gap i) / 11 % 11)) = true
        rw [Bool.false_or, hq]
        exact ih _ _ (Or.inl rfl)
    · rename_i ha
      have hm' : m ∣ 121 := by rcases hm with rfl|rfl <;> decide
      have hv : a i * inv121 (a i) ≡ 1 [MOD 121] := ((phase11 i).2 ha).1
      have hq : x * (x + gap i) * inv121 (a i) ≡ b (i+1) [MOD m] := by
        apply (he.mul_right _).trans
        rw [mul_right_comm]
        exact ((hv.of_dvd hm').mul_right _).trans (by rw [one_mul])
      change check11 k (i+1) m (x * (x + gap i) * inv121 (a i) % m) = true
      unfold Nat.ModEq at hq
      rw [hq]
      exact ih _ _ hm

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
lemma critical_table : ∀ i : Fin 8, ∀ x : Fin 121, (x.val + x.val + gap i) % 11 = 0 →
    check11 8 i 121 x = false := by
  decide +kernel

lemma Orbit.unit11 (hb : Orbit b) (i : ℕ) : (b i + b i + gap i) % 11 ≠ 0 := by
  intro he
  have hk := (hb.shift (i/8)).check11_ok 8 (i%8) 121 (Or.inr rfl)
  change check11 8 (i%8) 121 (b (8*(i/8)+i%8) % 121) = true at hk
  rw [show 8*(i/8)+i%8 = i by omega] at hk
  have hg : gap (i%8) = gap i := by
    unfold gap a
    rw [show (i%8+1)%8 = (i+1)%8 by omega]
  have hq := critical_table ⟨i%8,by omega⟩ ⟨b i%121,by omega⟩
  have hc : (b i%121 + b i%121 + gap (i%8)) % 11 = 0 := by
    rw [hg]
    omega
  have hfalse : false = true := (hq hc).symm.trans hk
  contradiction

lemma eleven_align (hb : Orbit b) (hc : Orbit c)
    (hs : ∀ i < n, i%4 = 2 ∨ i = 0 → b i % 11 = c i % 11) :
    ∀ i < n, b i ≡ c i [MOD 11] := by
  intro i hi
  induction i with
  | zero => exact hs _ hi (Or.inr rfl)
  | succ i ih =>
    by_cases h : (i+1)%4 = 2
    · exact hs _ hi (Or.inl h)
    have ha : a i ≠ 11 := (phase11 i).1.not.mpr (by omega)
    apply Nat.ModEq.cancel_left_of_coprime ((phase11 i).2 ha).2.gcd_eq_one
    rw [hb.step, hc.step]
    have hu := ih (by omega)
    exact hu.mul (hu.add_right _)

/-- A phase-zero comparison needs initial agreement modulo 11 in
addition to agreement immediately following each 11-phase. -/
theorem eleven_separation {k : ℕ} (hb : Orbit b) (hc : Orbit c)
    (hs : ∀ i < 8*k, i%4 = 2 ∨ i = 0 → b i % 11 = c i % 11) : 11^(2*k) ∣ c 0 - b 0 := by
  refine separation (L := 1) (hb.follows (8*k)) (hc.follows (8*k)) (by decide) ?_ ?_
  · rw [one_mul, a_product, pow_mul]
    exact pow_dvd_pow_of_dvd (by decide) k
  · refine ⟨_, (one_mul _).symm, Nat.Coprime.prod_right ?_⟩
    intro i hi
    have he := eleven_align hb hc hs i (mem_range.mp hi)
    rw [(by decide : Nat.Prime 11).coprime_iff_not_dvd]
    intro hd
    apply hb.unit11 i
    exact Nat.mod_eq_zero_of_dvd (((he.add_left (b i)).add_right _).dvd_iff (dvd_refl _)
      |>.mpr hd)

/-- The first 11-digit at phase 0 is determined by the preceding
phase 6 and its next image. This makes the phase-0 assumption redundant
when comparing two late shifts of one orbit. -/
lemma Orbit.two_steps (hb : Orbit b) (i m : ℕ) (hi : i%4 = 2)
    (hs : b i % 11 = b (i + 8*m) % 11) :
    b (i+2) % 11 = b (i+2 + 8*m) % 11 := by
  have step (j : ℕ) (hj : (j+3)%4 ≠ 0) (hh : b j ≡ b (j+8*m) [MOD 11]) :
      b (j+1) ≡ b (j+1+8*m) [MOD 11] := by
    have ha : a j ≠ 11 := (phase11 j).1.not.mpr hj
    apply Nat.ModEq.cancel_left_of_coprime ((phase11 j).2 ha).2.gcd_eq_one
    rw [show j+1+8*m = j+8*m+1 by omega, hb.step]
    have h := hb.step (j+8*m)
    rw [show a (j+8*m) = a j by rw [Nat.add_comm, a_shift],
        show gap (j+8*m) = gap j by
          unfold gap
          rw [show j+8*m+1 = 8*m+(j+1) by omega, a_shift]] at h
    rw [h]
    exact hh.mul (hh.add_right _)
  exact step (i+1) (by omega) (step i (by omega) hs)

theorem eleven_aperiodic (hb : Orbit b) (hmono : StrictMono b) (N m : ℕ) (hm : 0 < m) :
    ∃ i ≥ N, i%4 = 2 ∧ b i % 11 ≠ b (i+8*m) % 11 := by
  by_contra! h
  let t := N+1
  let k := b (8*(t+m)+0) - b (8*t+0)
  have hpow : 11^(2*k) ∣ k := by
    refine eleven_separation (hb.shift t) (hb.shift (t+m)) ?_
    intro i _ hi
    rw [show 8*(t+m)+i = 8*t+i+8*m by ring]
    rcases hi with hi|rfl
    · exact h _ (by unfold t; omega) (by omega)
    · have he := hb.two_steps (8*N+6) m (by omega) (h _ (by omega) (by omega))
      rwa [show 8*N+6+2 = 8*t+0 by unfold t; omega] at he
  have hbound : 11^(2*k) ≤ k :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt (hmono (by omega))) hpow
  rw [pow_mul] at hbound
  exact (Nat.lt_pow_self (by decide : 1 < 11^2)).not_ge hbound
end OddGreedy.Secants.Sixteen

#print axioms OddGreedy.Secants.Sixteen.eleven_separation
#print axioms OddGreedy.Secants.Sixteen.eleven_aperiodic
