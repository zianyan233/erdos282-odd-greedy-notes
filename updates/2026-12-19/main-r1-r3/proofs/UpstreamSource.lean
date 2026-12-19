import FreshBridge
import Crossing
import Aggregate
import SourceSquares

/-!
# Prime restrictions for the distinct odd greedy recursion

We use the previous reduction of the actual remainder function to positive
fresh steps. The hypotheses below include failure of eventual zero. There
is no bound on rises, drops, cancellation, or denominator prime counts.
-/

open Filter Erdos282 Finset
namespace OddGreedy.Source
open OddGreedy.Forced

noncomputable def A (x : ℚ) (i : ℕ) := U x (8 + i)
noncomputable def B (x : ℚ) (i : ℕ) := V x (8 + i)

variable {x : ℚ}

private theorem odd_ge_three {a b c e d g : ℕ}
    (s : Step a b c e d g) (hab : a < b) : 3 ≤ d := by
  have ho := Nat.odd_iff.mp s.on'
  by_contra hn
  have he := s.eq
  rw [show d = 1 by omega, mul_one] at he
  omega

private theorem ratio_step {a b c e d g : ℕ}
    (s : Step a b c e d g) (hab : a < b) (hg : 0 < g) :
    3 * a < 2 * b → 3 * c < e := by
  intro h
  have hde := s.eq'
  have hgap := s.gap
  apply (Nat.mul_lt_mul_left hg).mp
  by_cases hd : d = 3
  · rw [hd] at hde
    have he := s.eq
    rw [hd] at he
    nlinarith only [h, he, hde]
  · have hd' := odd_ge_three s hab
    have hp := Nat.mul_le_mul_left b (show 4 ≤ d by omega)
    nlinarith only [h, hp, hde, hgap]

/-- The actual remainders, starting at index eight, yield all the finite
prefixes with a common sequence of choices. -/
theorem prefixes (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    (h : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0)) :
    ∃ d g : ℕ → ℕ, 5 ≤ d 0 ∧ (∀ i, Odd (d i)) ∧
      ∀ n, Prefix (A x) (B x) d g n := by
  have info (t : ℕ) (ht : 6 ≤ t) :
      U x t < V x t ∧ ∃ d g, Step (U x t) (V x t) (U x (t+1)) (V x (t+1)) d g :=
    (tail_info (ready_inf hx hx_den h ht)).2
  have steps : ∀ i, ∃ d g, Step (A x i) (B x i) (A x (i+1)) (B x (i+1)) d g :=
    fun i => (info (8+i) (by omega)).2
  choose d g hs using steps
  have hd (i : ℕ) : 3 ≤ d i := odd_ge_three (hs i) (info (8+i) (by omega)).1
  have ha (i : ℕ) : 0 < A x i := lt_of_lt_of_le (by decide : 0 < 2)
    (two_inf hx hx_den h (show 6 ≤ 8+i by omega))
  have hg (i : ℕ) : 0 < g i := by have := Nat.odd_iff.mp (hs i).odd.1; omega
  refine ⟨d,g,?_, fun i => (hs i).on', fun n => ?_⟩
  · obtain ⟨h₆,d₆,g₆,s₆⟩ := info 6 le_rfl
    obtain ⟨h₇,d₇,g₇,s₇⟩ := info 7 (by decide)
    have h₁ : 3 * U x 7 < 2 * V x 7 := by
      have hl := Nat.mul_le_mul_left (V x 6) (odd_ge_three s₆ h₆)
      have hde := s₆.eq'
      have hgap := s₆.gap
      have hg₆ : 0 < g₆ := by have := Nat.odd_iff.mp s₆.odd.1; omega
      apply (Nat.mul_lt_mul_left hg₆).mp
      nlinarith only [h₆, hl, hde, hgap]
    have h₂ : 3 * A x 0 < B x 0 := ratio_step s₇ h₇
      (by have := Nat.odd_iff.mp s₇.odd.1; omega) h₁
    have he := (hs 0).eq
    have ho := Nat.odd_iff.mp (hs 0).on'
    by_contra hn
    have hl := Nat.mul_le_mul_left (A x 0) (show d 0 ≤ 3 by omega)
    nlinarith only [h₂, he, hl, Nat.zero_le (g 0 * A x (0+1))]
  · exact ⟨fun i _ => ha i, fun i _ => (ha i).trans (info (8+i) (by omega)).1,
      fun i _ => (hs i).ab, fun i _ => by have := hd i; omega, fun i _ => hg i,
      fun i _ => (hs i).eq, fun i _ => (hs i).eq', fun i _ => (hs i).gap⟩

/-- An exceptional set of indices can depend on n and on the prime cutoff Y. -/
def Outside (b d g : ℕ → ℕ) (n Y : ℕ) (E : Finset ℕ) : Prop :=
  E ⊆ range n ∧ ∀ i < n, i ∉ E → g i = 1 ∧ ∀ p ∈ (d i).primeFactors,
    Y < p ∧ (b n).factorization p = (d i).factorization p ∧
    ¬p ∣ b 0 ∧ ∀ j < n, j ≠ i → ¬p ∣ d j

theorem Prefix.exceptions {a b d g : ℕ → ℕ} {n Y : ℕ}
    (h : Prefix a b d g n) (odd : ∀ j < n, Odd (d j)) (hy : 8 ≤ Y) :
    ∃ E, Outside b d g n Y E ∧ E.card ≤ Y.primeCounting + Nat.log 3 (2^n * a 0) := by
  obtain ⟨E, he, hle, hp⟩ := h.isolated_labels odd (S := Y.primesLE)
    (fun q hq _ hlt => Nat.mem_primesLE.mpr ⟨by omega, hq⟩)
  rw [Nat.primesLE_card_eq_primeCounting] at hle
  refine ⟨E, ⟨he, ?_⟩, hle.trans (Nat.add_le_add_left (Nat.log_mono_right h.cost_le) _)⟩
  intro i hi hE
  obtain ⟨hg,hs⟩ := hp i hi hE
  refine ⟨hg, fun p hm => ⟨?_,(hs p hm).2⟩⟩
  by_contra! hlt
  exact (hs p hm).1 (Nat.mem_primesLE.mpr ⟨hlt, (Nat.mem_primeFactors.mp hm).1⟩)


private theorem density_bound (c : ℕ) (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n.primeCounting : ℝ) + Nat.log 3 (2^n * c) ≤
      (Real.log 2 / Real.log 3 + ε) * n := by
  have tn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := Real.tendsto_log_atTop.comp tn
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp : 0 < ε/2 := by positivity
  filter_upwards [tn.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1)),
    ht.eventually (eventually_ge_atTop ((Real.log 4+1)/(ε/2))),
    tn.eventually (eventually_ge_atTop (Real.log c / ((ε/2) * Real.log 3))),
    eventually_ge_atTop 2] with n hpi hl hc' hn
  change (Real.log 4+1)/(ε/2) ≤ Real.log (n:ℝ) at hl
  rw [Nat.floor_natCast] at hpi
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hpi' : (n.primeCounting : ℝ) ≤ ε/2*n := by
    refine hpi.trans ((div_le_iff₀ (Real.log_pos hn')).mpr ?_)
    have hh := (div_le_iff₀ hp).mp hl
    nlinarith [mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ n by positivity)]
  have hpow := Nat.pow_log_le_self 3 (by positivity : 2^n*c ≠ 0)
  have hr : (3:ℝ)^Nat.log 3 (2^n*c) ≤ 2^n * (c:ℝ) := by exact_mod_cast hpow
  have hr' := Real.log_le_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hr'
  have hcc := (div_le_iff₀ (mul_pos hp h3)).mp hc'
  have hu : (Nat.log 3 (2^n*c) : ℝ) ≤ (Real.log 2 / Real.log 3 + ε/2) * n := by
    apply (mul_le_mul_iff_left₀ h3).mp
    have hx : Real.log 3 * (Real.log 2 / Real.log 3) = Real.log 2 :=
      mul_div_cancel₀ _ h3.ne'
    nlinarith only [hr', hcc, congrArg (fun z : ℝ => z * n) hx]
  linarith


/-- Every hypothetical counterexample supplies actual reduced remainders
with the indicated density of completely isolated labels at a growing
prime cutoff, independent triples of square classes, and both
smoothness estimates on the same choices. -/
theorem upstream_restrictions (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    (h : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0)) :
    ∃ d g : ℕ → ℕ, (∀ n, Prefix (A x) (B x) d g n) ∧
      (∀ i, onset (A x 0) ≤ i →
        TripleFree (K (A x) (B x) g i) (H (A x) d g i) (H (A x) d g (i+1))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ E, Outside (B x) d g n n E ∧
        (1 - Real.log 2 / Real.log 3 - ε) * n ≤ ((range n \ E).card : ℝ)) ∧
      (∀ θ : ℝ, 0 < θ → ∃ C : ℕ, ∀ (n : ℕ) (S : Finset ℕ) (W : ℕ → Finset ℕ),
        (∀ i < n, W i ⊆ S) → (smooth d W θ n).card ≤ C + min (logStar n * S.card)
          (Nat.log 2 (n + A x 0) + (S ∩ (B x n).primeFactors).card)) := by
  obtain ⟨d,g,hd,ho,hp⟩ := prefixes hx hx_den h
  refine ⟨d,g,hp,?_,?_,?_⟩
  · have ha (j : ℕ) : 2 ≤ A x j := two_inf hx hx_den h (show 6 ≤ 8+j by omega)
    intro i hi
    exact (hp (i+3)).late_triple hd (by omega) hi (ha i) (ha (i+1))
  · intro ε he
    filter_upwards [density_bound _ ((hp 0).apos 0 le_rfl) he, eventually_ge_atTop 8]
      with n hle hn
    obtain ⟨E,he',hec⟩ := (hp n).exceptions (fun j _ => ho j) hn
    refine ⟨E, he', ?_⟩
    have hl : (n : ℝ) ≤ (range n \ E).card +
        ((n.primeCounting : ℝ) + Nat.log 3 (2^n * A x 0)) := by
      have hs := le_card_sdiff E (range n)
      rw [card_range] at hs
      exact_mod_cast (show n ≤ (range n \ E).card +
        (n.primeCounting + Nat.log 3 (2^n * A x 0)) by omega)
    linarith
  · intro θ ht
    obtain ⟨C,hC⟩ := smoothness ht (A x 0)
    exact ⟨C,fun n _ _ hw => hC (hp n) rfl hd hw⟩


open OddGreedy.Crossing

theorem upstream_power_loss (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    (h : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0))
    {s n p k : ℕ} (hs : 6 ≤ s)
    (hr : ∀ j < n, U x (s+(j+1)) ≤ U x (s+j)+3)
    (hp : p.Prime) (hl : 3<p) (hk : 0<k) (hb : p^k ∣ V x s)
    (ha : U x s + 4*period ((2*p+4)*3) ≤ U x (s+n)) :
    ∃ j < n, ∃ d g : ℕ,
      Step (U x (s+j)) (V x (s+j)) (U x (s+(j+1))) (V x (s+(j+1))) d g ∧
      p^(k+1) ∣ g := by
  have info (j : ℕ) := (tail_info (ready_inf hx hx_den h (show 6 ≤ s+j by omega))).2
  have steps (j : ℕ) : ∃ d g, Step (U x (s+j)) (V x (s+j))
      (U x (s+(j+1))) (V x (s+(j+1))) d g := by
    rw [← Nat.add_assoc]
    exact (info j).2
  choose d g st using steps
  have ha' (j : ℕ) : 0 < U x (s+j) :=
    lt_of_lt_of_le (by decide : 0 < 2) (two_inf hx hx_den h (show 6 ≤ s+j by omega))
  have tr : Trace (fun j => U x (s+j)) (fun j => V x (s+j)) d g n 3 := by
    refine ⟨⟨fun i _ => ha' i,fun i _ => (ha' i).trans (info i).1,fun i _ => (st i).ab,
      fun i _ => by have := Nat.odd_iff.mp (st i).on'; omega,
      fun i _ => by have := Nat.odd_iff.mp (st i).odd.1; omega,
      fun i _ => (st i).eq,fun i _ => (st i).eq',fun i _ => (st i).gap⟩,
      hr,fun i _ => (st i).on',fun i _ => (st i).odd.1,?_⟩
    intro i _
    have he := congrArg (fun z => z%2) (st i).eq
    simp only [Nat.mul_mod,Nat.add_mod,Nat.mod_mod,Nat.odd_iff.mp (st i).on',
      Nat.odd_iff.mp (st i).odd.1, Nat.odd_iff.mp (st i).ob,one_mul,mul_one] at he
    omega
  obtain ⟨j,hj,hg⟩ := tr.power_loss hp hl hk hb ha
  exact ⟨j,hj,d j,g j,st j,hg⟩

end OddGreedy.Source
#check type_of% @Erdos282.erdos_282
#print axioms OddGreedy.Source.prefixes
#print axioms OddGreedy.Source.Prefix.exceptions
#print axioms OddGreedy.Source.upstream_restrictions
#print axioms OddGreedy.Source.upstream_power_loss
