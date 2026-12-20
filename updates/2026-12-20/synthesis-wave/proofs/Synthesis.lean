import Rounded
import Pressure
import Pincer

/-!
# Eliminating terminal prime support at a finite crossing

The prefix and the subsequent interval may have different rise behavior.
A lower bound on denominator support from the prefix and an upper bound
from the later crossing give direct restrictions on the observed labels and
the number of different large downward steps.
-/

namespace OddSynthesis
open OddAudit OddBudget OddProjective OddGreedy.Pressure Erdos282 Filter

variable {x : ℚ} {s n T L C r v m l k M : ℕ}

/-- At any crossing, prime powers before the cut and distinct deep falls
after it must together cover the cost on the left side. No support counts
at the cut occur in the statement. -/
theorem coupled (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (bad : ¬ (greedyUnitFractionRem {i | Odd i} x =ᶠ[atTop] 0))
    (rise : ∀ j, n ≤ j → j < T → A x s (j+1) ≤ A x s j + 3)
    (time : n ≤ T) (high : A x s n + 3 * B x s n ≤ A x s T)
    (hL : 3 < L) (ha : A x s n ≤ L^2) (base : (B x s 0 + 1)*M ≤ L)
    (hr : r ≤ v) (hv : 0 < v) (hC : 0 < C) (hM : 0 < M)
    (scale : C * 2^(v+r) * 4^v ≤ M^(2*r))
    (rate : 2^l * v^m ≤ (v+2*r)^m) (hn : n ≤ l*k) :
    21*n + 12*((B x s 0).primeFactors.card + surplus (label x s) n) + A x s n ≤
      12*(L + m*k + powers (label x s) n + (drops (A x s) n T L C v r).card) +
        A x s 0 + 3 * excessRise (A x s) n + 12 := by
  obtain ⟨g,h,_⟩ := upstream_rounded hx ho hs bad
  have := power_pressure h n
  have := upstream_pressure hx ho hs bad rise time high hL ha base hr hv hC hM scale rate hn
  omega

/-- A concrete exponent of one fifth. The coefficient ratio 12/7 in
the packing argument is strictly below 7/4. -/
theorem fifth (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (bad : ¬ (greedyUnitFractionRem {i | Odd i} x =ᶠ[atTop] 0))
    (rise : ∀ j, n ≤ j → j < T → A x s (j+1) ≤ A x s j + 3)
    (time : n ≤ T) (high : A x s n + 3 * B x s n ≤ A x s T)
    (ha : A x s n ≤ L^2) (base : (B x s 0 + 1)*128 ≤ L) :
    3*n + 84*((B x s 0).primeFactors.card + surplus (label x s) n) + 7*A x s n ≤
      84*(L + 12 + powers (label x s) n + (drops (A x s) n T L 1 4 1).card) +
        7*(A x s 0 + 3 * excessRise (A x s) n + 12) := by
  have := coupled (n := n) (m := 12) (l := 7) (k := n/7+1) (v := 4) (r := 1) (C := 1)
    hx ho hs bad rise time high (by omega) ha base (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega)
  omega

/-- A single crossing can certify the exact upstream conclusion through
an elementary count of prime powers and fifth-root drops. -/
theorem terminate_of_fifth (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ j, n ≤ j → j < T → A x s (j+1) ≤ A x s j + 3)
    (time : n ≤ T) (high : A x s n + 3 * B x s n ≤ A x s T)
    (ha : A x s n ≤ L^2) (base : (B x s 0 + 1)*128 ≤ L)
    (test : 84*(L + 12 + powers (label x s) n + (drops (A x s) n T L 1 4 1).card) +
        7*(A x s 0 + 3 * excessRise (A x s) n + 12) <
      3*n + 84*((B x s 0).primeFactors.card + surplus (label x s) n) + 7*A x s n) :
    greedyUnitFractionRem {i | Odd i} x =ᶠ[atTop] 0 := by
  by_contra bad
  exact test.not_ge (fifth hx ho hs bad rise time high ha base)

open OddGreedy.Source.Pincer

/-- Completely unrestricted earlier rises. A density above nine tenths
of labels with two large prime divisors forces many later falls of
exponent 2/11 when the additive errors are small. -/
theorem split_drops (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (bad : ¬ (greedyUnitFractionRem {i | Odd i} x =ᶠ[atTop] 0))
    (rise : ∀ j, n ≤ j → j < T → A x 8 (j+1) ≤ A x 8 j + 3)
    (time : n ≤ T) (high : A x 8 n + 3 * B x 8 n ≤ A x 8 T)
    (ha : A x 8 n ≤ L^2) (base : (B x 8 0 + 1)*256 ≤ L)
    {t Y : ℕ} (hy : 1 < Y) (ht : n + A x 8 0 ≤ 2^t) :
    10 * (OddGreedy.Source.Pincer.split (labels x) n Y).card ≤
      9*n + 10*(L + 19 + (drops (A x 8) n T L 1 9 2).card +
        Nat.log Y (2^n * A x 8 0) + (t+1)) := by
  obtain ⟨g,h₀,h,_⟩ := actual hx ho bad
  have hs : n + (OddGreedy.Source.Pincer.split (labels x) n Y).card ≤
      (B x 8 n).primeFactors.card + Nat.log Y (2^n * A x 8 0) + (t+1) :=
    splits (h n) h₀ hy ht
  have hp := upstream_pressure (n := n) (m := 19) (l := 10) (k := n/10+1)
    (v := 9) (r := 2) (C := 1) hx ho (by decide : 6 ≤ 8) bad rise time high
    (by omega) ha base (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  omega

#print axioms coupled
#print axioms fifth
#print axioms terminate_of_fifth
#print axioms split_drops
end OddSynthesis
