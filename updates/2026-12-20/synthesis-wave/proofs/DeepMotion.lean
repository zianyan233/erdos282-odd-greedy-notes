import DeepCRT

/-!
# Charging exceptional advances of the odd numerator

The period is twice an odd divisor of the denominator at the cut. A cumulative budget moves
the whole forbidden block. Only a new odd record can require a payment.
-/

open Finset OddAudit OddAudit.GeminiLogLog OddGreedy.Pressure
namespace OddGreedy.Deep
variable {a b d g E : ℕ → ℕ} {D k n T : ℕ}

theorem twice (h : Trace a b d g) (i : ℕ) : a (i+1) < 2*a i :=
  (Nat.le_mul_of_pos_left _ (h.gpos i)).trans_lt (h.step i).gap

def scale (b : ℕ → ℕ) (n : ℕ) := (b 0+1)^(2^n)

theorem before (h : Trace a b d g) {j : ℕ} (hj : j ≤ n) : a j < scale b n := by
  have le := Nat.pow_le_pow_right (Nat.succ_pos (b 0))
    (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  exact (h.proper j).trans_le ((Nat.le_succ _).trans ((height h j).trans le))

set_option maxHeartbeats 600000 in
theorem moving {P R u : ℕ} (h : Trace a b d g)
    (bpos : 0 < P) (bo : P % 2 = 1) (hb : P ≤ R) (ub : u < P)
    (small : ∀ {j}, j ≤ n → a j < R)
    (div : ∀ r < k, ∃ p, p.Prime ∧ p ∣ u+r ∧ p ∣ P ∧ ∀ j, n ≤ j → j ≤ T → p ∣ b j)
    (mono : Monotone E)
    (jump : ∀ j, n+2 ≤ j → j ≤ T → a j % 2 = 1 →
      ∃ i < j, a i % 2 = 1 ∧ a j ≤ a i + 2*k + (E j - E i)) :
    a T < 16*R^2*(E T+1) := by
  let z := fun j => 2*u+(2*R+1)*P + 2*(P*E j)
  have low (j) : 2*R < z j := by
    have := Nat.mul_le_mul_left (2*R+1) (show 1 ≤ P by omega)
    unfold z
    omega
  have odd (j) : z j % 2 = 1 := by
    unfold z
    rw [add_mul,one_mul,mul_assoc]
    omega
  have moves (i j) (ij : i ≤ j) : z i + (E j-E i) ≤ z j := by
    have he := mono ij
    have hm := Nat.mul_le_mul_left (P-1) he
    rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul] at hm
    have := Nat.mul_le_mul_right (E i) (show 1 ≤ P by omega)
    have := Nat.mul_le_mul_right (E j) (show 1 ≤ P by omega)
    unfold z
    omega
  have prev (j) (hj : j ≤ n+1) : a j < 2*R := by
    rcases le_or_gt j n with le|gt
    · have hh : a j < R := small le
      omega
    have hh : a n < R := small le_rfl
    rw [show j = n+1 by omega]
    have := twice h n
    omega
  have bd (j) : j ≤ T → a j % 2 = 1 → a j < z j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro ht ho
      rcases le_or_gt j (n+1) with le|lt
      · exact (prev j le).trans (low j)
      obtain ⟨i,ij,oi,up⟩ := jump j lt ht ho
      have pi := ih i ij (ij.le.trans ht) oi
      have mv := moves i j ij.le
      by_contra! ge
      have oj := odd j
      let r := (a j-z j)/2
      have small : r < k := by unfold r; omega
      have eq : a j = z j+2*r := by unfold r; omega
      obtain ⟨p,pp,dv,old,keep⟩ := div r small
      have bad : p ∣ a j := by
        rw [eq,show z j+2*r = 2*(u+r) + (2*R+1+2*E j)*P by unfold z; ring]
        exact dvd_add (dvd_mul_of_dvd_right dv 2) (dvd_mul_of_dvd_right old _)
      exact Nat.not_coprime_of_dvd_of_dvd pp.one_lt bad (keep j (by omega) ht) (h.step j).ab
  have top : a T < 2*z T := by
    by_cases le : T ≤ n+1
    · have := (prev T le).trans (low T)
      omega
    have hp := parity_alt h (T-1)
    have tp := twice h (T-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ T)] at hp tp
    by_cases ot : a T % 2 = 1
    · have := bd T le_rfl ot
      omega
    have := bd (T-1) (by omega) (by omega)
    have := moves (T-1) T (by omega)
    omega
  apply top.trans_le
  change 2*z T ≤ 16*R^2*(E T+1)
  have hs : R ≤ R^2 := Nat.le_self_pow (by decide) R
  have bm := Nat.mul_le_mul_left (2*R+1) hb
  have em := Nat.mul_le_mul_right (E T) (hb.trans hs)
  unfold z
  nlinarith only [bm,em,ub,hb,hs,Nat.zero_le (R^2*E T)]

theorem motion (h : Trace a b d g) (time : n ≤ T)
    (hD : 0 < D) (base : ∀ j, n ≤ j → j ≤ T → D ∣ b j)
    (size : k*D.totient + D.primeFactors.card + (leaks b n T).card ≤
      (b n).primeFactors.card)
    (mono : Monotone E)
    (jump : ∀ j, n+2 ≤ j → j ≤ T → a j % 2 = 1 →
      ∃ i < j, a i % 2 = 1 ∧ a j ≤ a i + 2*(k*D) + (E j - E i)) :
    a T < 16*(scale b n)^2*(E T+1) := by
  obtain ⟨u,ub,div⟩ := block h time hD base size
  apply moving h ((h.apos n).trans (h.proper n)) (Nat.odd_iff.mp (h.step n).ob)
    ((Nat.le_succ _).trans (height h n)) ub (fun hj => before h hj) _ mono jump
  intro r hr
  obtain ⟨p,pp,dv,keep⟩ := div r hr
  exact ⟨p,pp,dv,keep n le_rfl time,keep⟩

end OddGreedy.Deep
