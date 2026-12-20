import DeepResults

/-!
# A numerator-only criterion allowing exceptional rises and cancellations

The bill includes the amount of excess on a large rise and one unit for
each decrease. Its growth is compared to the running maximum.
-/

open Finset Filter Erdos282 OddAudit OddAudit.GeminiLogLog
namespace OddGreedy.Deep
variable {a b d g E : ℕ → ℕ} {p q w C F H N s : ℕ} {x : ℚ}

def charge (a : ℕ → ℕ) (p q C i : ℕ) :=
  (q*(a (i+1)-a i) - (p*ll (a i)+C)) + if a (i+1) < a i then 1 else 0

def bill (a : ℕ → ℕ) (p q C T : ℕ) := ∑ i ∈ range T, charge a p q C i

theorem bill_mono (a : ℕ → ℕ) (p q C : ℕ) : Monotone (bill a p q C) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold bill
  rw [sum_range_succ]
  omega

theorem bill_rise (hq : 0 < q) (a : ℕ → ℕ) (p C i : ℕ) :
    q*(a (i+1)-a i) ≤ p*ll (a i)+C+q*(bill a p q C (i+1)-bill a p q C i) := by
  have le := Nat.le_mul_of_pos_left (charge a p q C i) hq
  unfold bill
  rw [sum_range_succ,Nat.add_sub_cancel_left]
  unfold charge at *
  omega

theorem bill_fall {i : ℕ} (drop : a (i+1) < a i) :
    bill a p q C i < bill a p q C (i+1) := by
  unfold bill
  rw [sum_range_succ]
  unfold charge
  rw [if_pos drop]
  omega

theorem finite_forces_runs (mono : Monotone E)
    (fall : ∀ i, a (i+1) < a i → E i < E (i+1))
    (finite : ∃ M, ∀ i, E i ≤ M) : Runs a := by
  classical
  let K := Nat.find finite
  have bound : ∀ i, E i ≤ K := Nat.find_spec finite
  have hit : ∃ i, K ≤ E i := by
    by_contra! no
    have := no 0
    exact Nat.find_min finite (show K-1 < K by omega) (fun j => by have := no j; omega)
  obtain ⟨i,hi⟩ := hit
  intro L
  refine ⟨i,?_⟩
  intro j hj _
  exact le_of_not_gt fun lt =>
    (fall j lt).not_ge ((bound _).trans (hi.trans (mono hj)))

theorem discharge (h : Trace a b d g) (mono : Monotone E)
    (fall : ∀ i, a (i+1) < a i → E i < E (i+1))
    (cost : ∀ T ≥ N, 0 < a T → (E T+1)^(H+1) ≤ F*(peak a T)^H)
    (bound : ∃ M, ∀ i, a i ≤ M) : False := by
  apply runs_unbounded h _ bound
  obtain ⟨M,le⟩ := bound
  apply finite_forces_runs mono fall
  refine ⟨E N+F*M^H,?_⟩
  intro i
  rcases le_total N i with late|early
  · have up := (cost i late (h.apos i)).trans (Nat.mul_le_mul_left F
      (Nat.pow_le_pow_left (peak_le (fun j _ => le j)) H))
    have := Nat.le_self_pow (by omega : H+1 ≠ 0) (E i+1)
    omega
  have := mono early
  omega

/-- This includes the slope one endpoint when the downward quotient is bounded. -/
theorem terminates_of_bill (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (hq : 0 < q) (rate : p+w < q ∨ (p = q ∧ w = 0))
    (down : ∀ i ≥ N, q*ll (A x s i / A x s (i+1)) ≤ w*ll (A x s i)+C)
    (cost : ∀ T ≥ N, 0 < A x s T →
      (bill (A x s) p q C T+1)^(H+1) ≤ F*(peak (A x s) T)^H) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨d,g,h⟩ := upstream hx ho bad hs
  have mono := bill_mono (A x s) p q C
  have pay : Affordable (A x s) (bill (A x s) p q C) F H N :=
    fun T ht _ => cost T ht (h.apos T)
  apply discharge h mono (fun _ lt => bill_fall lt) cost
  rcases rate with rate|⟨rfl,rfl⟩
  · exact bounded_of_steps hx ho hs rate mono (fun i _ => bill_rise hq _ p C i) pay down
  apply bounded_at_one (C := C) (K := tower (C+1)) hx ho hs mono _ pay
  · intro i hi
    have le := down i hi
    have := Nat.le_mul_of_pos_left (ll (A x s i / A x s (i+1))) hq
    by_contra! big
    have low := ll_mono big.le
    rw [tower_ll] at low
    omega
  intro i _
  apply Nat.le_of_mul_le_mul_left _ hq
  rw [mul_add,mul_add]
  have := bill_rise hq (A x s) p C i
  have := Nat.le_mul_of_pos_left C hq
  omega

end OddGreedy.Deep
