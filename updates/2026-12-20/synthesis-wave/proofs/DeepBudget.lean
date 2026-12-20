import DeepCut
import DeepHeight

/-!
# A joint budget for losses, odd records and exceptional rises

The leakage and power tests only apply at visits to the running maximum.
For a rise one can choose any earlier odd numerator as the reference.
-/

open Finset Filter Erdos282 OddAudit OddAudit.GeminiLogLog OddGreedy.Burn
namespace OddGreedy.Deep
variable {a b d g E : ℕ → ℕ} {D p q w C F H N s : ℕ} {x : ℚ}

/-- At a nonrecord odd target, any earlier odd value at least as large works. -/
def Advances (a E : ℕ → ℕ) (p q C N : ℕ) : Prop :=
  ∀ j, N+2 ≤ j → a j % 2 = 1 →
    ∃ i < j, a i % 2 = 1 ∧
      q*(a j - a i) ≤ p*ll (peak a j)+C+q*(E j-E i)

/-- Only old prime disappearances since this cut are counted. -/
def Attrition (a b : ℕ → ℕ) (w q C N : ℕ) : Prop :=
  ∀ n T, N ≤ n → n ≤ T → peak a T = a T →
    q*(leaks b n T).card ≤ w*ll (peak a T)+C

def Affordable (a E : ℕ → ℕ) (F H N : ℕ) : Prop :=
  ∀ T, N ≤ T → peak a T = a T → (E T+1)^(H+1) ≤ F*(peak a T)^H

theorem tighten {n k T : ℕ} (hq : 0 < q) (late : N ≤ n)
    (adv : Advances a E p q C N)
    (room' : p*ll (peak a T)+C ≤ q*(2*(k*D))) :
    ∀ j, n+2 ≤ j → j ≤ T → a j % 2 = 1 →
      ∃ i < j, a i % 2 = 1 ∧ a j ≤ a i + 2*(k*D) + (E j - E i) := by
  intro j hj ht odd
  obtain ⟨i,ij,oi,cost⟩ := adv j (by omega) odd
  have cap := (Nat.add_le_add_right
    (Nat.mul_le_mul_left p (ll_mono (peak_mono a ht))) C).trans room'
  have le : a j - a i ≤ 2*(k*D)+(E j-E i) := by
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [mul_add]
    exact cost.trans (Nat.add_le_add_right cap _)
  exact ⟨i,ij,oi,by omega⟩

/-- The rate inequality permits a positive linear loss allowance on the
double logarithmic scale, and a separate power allowance for outliers. -/
theorem bounded (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (hD : 0 < D) (hq : 0 < q) (rate : p*D.totient + 2*w*D < 2*q*D)
    (base : ∀ j ≥ N, D ∣ B x s j) (mono : Monotone E)
    (adv : Advances (A x s) E p q C N)
    (loss : Attrition (A x s) (B x s) w q C N)
    (pay : Affordable (A x s) E F H N) :
    ∃ M, ∀ i, A x s i ≤ M := by
  by_contra hu
  have bad := survives hu
  obtain ⟨d,g,h⟩ := upstream hx ho bad hs
  let L := Nat.log 2 (roof (B x s) F H)+3
  obtain ⟨n,k,late,cap,many⟩ := cut hx bad hD hq rate s L C N
  obtain ⟨T,nt,high,rec',low⟩ := crossing h hu F H n
  have price := loss n T late nt.le rec'
  have stock := many _ (price.trans (Nat.add_le_add_right (Nat.mul_le_mul_left w low) C))
  have room' := (Nat.add_le_add_right (Nat.mul_le_mul_left p low) C).trans cap
  have up := motion h nt.le hD (fun j hj _ => base j (late.trans hj)) stock mono
    (tighten hq late adv room')
  have spend := pay T (late.trans nt.le) rec'
  rw [rec'] at spend
  exact high.not_gt (absorb spend up)

/-- Unbounded lengths of consecutive nondecreases suffice to exclude a
bounded survivor. This does not ask for all steps to be nondecreasing. -/
def Runs (a : ℕ → ℕ) : Prop :=
  ∀ L, ∃ i, ∀ j, i ≤ j → j < i+L → a j ≤ a (j+1)

theorem runs_unbounded (h : Trace a b d g) (runs : Runs a) :
    ¬ ∃ M, ∀ i, a i ≤ M := by
  rintro ⟨M,bound⟩
  obtain ⟨i,inc⟩ := runs (M+1)
  have le (k) : k ≤ M+1 → k ≤ a (i+k) := by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have := inc (i+k) (by omega) (by omega)
      have := parity_alt h (i+k)
      rw [← add_assoc]
      omega
  exact (Nat.lt_succ_self M).not_ge ((le _ le_rfl).trans (bound _))

theorem terminates (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (hD : 0 < D) (hq : 0 < q) (rate : p*D.totient + 2*w*D < 2*q*D)
    (base : ∀ j ≥ N, D ∣ B x s j) (mono : Monotone E)
    (adv : Advances (A x s) E p q C N)
    (loss : Attrition (A x s) (B x s) w q C N)
    (pay : Affordable (A x s) E F H N) (runs : Runs (A x s)) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨_,_,h⟩ := upstream hx ho bad hs
  exact runs_unbounded h runs (bounded hx ho hs hD hq rate base mono adv loss pay)

end OddGreedy.Deep
