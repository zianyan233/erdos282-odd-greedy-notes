import DeepCRT

/-!
# Paying for the uncovered offsets out of the fixed start support estimate

Here p/q measures two-step advances of odd records and w/q measures
disappearances of old primes. Both are rates per binary double logarithm.
-/

open Finset Filter Erdos282 OddAudit OddGreedy.Burn
namespace OddGreedy.Deep
variable {D p q w C L M n t k : ℕ} {x : ℚ} {s : ℕ}

set_option maxHeartbeats 600000 in
theorem allocate (hD : 0 < D) (hq : 0 < q)
    (rate : p*D.totient + 2*w*D < 2*q*D) (L C M : ℕ) :
    ∃ n k t, M ≤ n ∧ n+M ≤ 2^t ∧
      p*(n+L)+C ≤ q*(2*(k*D)) ∧
      q*(k*D.totient+D.primeFactors.card+t+11) + (w*(n+L)+C) ≤ q*n := by
  let m := D.totient+3
  let f := 2*q*D*m
  let t := f+M+p*L+C+w*L+q*(D.primeFactors.card+11)+4
  let n := f*t
  let k := (p*m+1)*t
  have four : 4 ≤ t := by unfold t; omega
  have hp : 0 < f := by unfold f m; positivity
  have tf : f+M ≤ t := by unfold t; omega
  have nt : t ≤ n := Nat.le_mul_of_pos_left t hp
  have sq : n+M ≤ t^2 := by
    have mt : M ≤ M*t := Nat.le_mul_of_pos_right M (by omega)
    have := Nat.mul_le_mul_right t tf
    rw [add_mul] at this
    unfold n
    rw [sq]
    omega
  refine ⟨n,k,t,by omega,sq.trans (square_exp four),?_,?_⟩
  · have ct : p*L+C ≤ t := by unfold t; omega
    have le : t ≤ 2*q*D*t := Nat.le_mul_of_pos_left _ (by positivity)
    calc
      p*(n+L)+C = p*n+(p*L+C) := by ring
      _ ≤ p*n+2*q*D*t := Nat.add_le_add_left (ct.trans le) _
      _ = q*(2*(k*D)) := by unfold k n f; ring
  have ct : w*L+C+q*(D.primeFactors.card+11) ≤ t := by unfold t; omega
  have lq : t ≤ q*t := Nat.le_mul_of_pos_left t hq
  have margin : w*L+C+q*(D.primeFactors.card+11) ≤ 2*q*t := by
    rw [mul_assoc]
    omega
  have core : q*(k*D.totient) + w*n + 3*q*t ≤ q*n := by
    calc
      _ = (p*D.totient+2*w*D+1)*(q*m*t) := by unfold k n f m; ring
      _ ≤ (2*q*D)*(q*m*t) := Nat.mul_le_mul_right _ rate
      _ = q*n := by unfold n f; ring
  linarith only [core,margin]

theorem cut (hx : x ∈ Set.Ioo 0 1)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (hD : 0 < D) (hq : 0 < q) (rate : p*D.totient+2*w*D < 2*q*D)
    (s L C M : ℕ) :
    ∃ n k, M ≤ n ∧ p*(n+L)+C ≤ q*(2*(k*D)) ∧
      ∀ W, q*W ≤ w*(n+L)+C →
        k*D.totient + D.primeFactors.card + W ≤ (B x s n).primeFactors.card := by
  obtain ⟨n,k,t,hn,exp,cap,space⟩ := allocate hD hq rate L C (M+s+49+x.num.toNat)
  have rk := rank (s := s) (n := n) (t := t) hx bad (by omega)
  refine ⟨n,k,by omega,cap,?_⟩
  intro W cost
  have le : k*D.totient+D.primeFactors.card+t+11+W ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [mul_add]
    exact (Nat.add_le_add_left cost _).trans space
  omega

end OddGreedy.Deep
