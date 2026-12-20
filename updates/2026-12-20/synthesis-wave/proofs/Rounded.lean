import Potential
import BudgetR2
import Rotation

/-!
Rounded cancellation prices simultaneously bound the loss of distinct primes
and the number of exceptional choices. This links the truncation estimate from
BudgetR2 with the purity count from Rotation, on the very same reduced trace.
-/

namespace OddSynthesis

open OddAudit OddBudget OddProjective Finset Filter Erdos282

variable {a b d g : ℕ → ℕ} {x : ℚ} {m : ℕ}

/-- Total excess additive rise above three. -/
def excessRise (a : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, (a (i+1) - (a i + 3))

def rounded (g : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, Nat.log 3 (g i)

theorem prefixTrace (h : Trace a b d g) (n : ℕ) : OddGreedy.Source.Prefix a b d g n :=
  ⟨fun i _ => h.apos i, fun i _ => (h.apos i).trans (h.proper i),
    fun i _ => (h.step i).ab, fun i _ => Nat.zero_lt_one.trans (h.dlarge i),
    fun i _ => h.gpos i, fun i _ => (h.step i).eq, fun i _ => (h.step i).eq',
    fun i _ => (h.step i).gap⟩

theorem legal (h : Trace a b d g) (i : ℕ) : Legal (a i) (a (i+1)) (g i) := by
  have s := h.step i
  have he := congrArg (fun z => z%2) s.eq
  simp only [Nat.mul_mod,Nat.add_mod,Nat.mod_mod,Nat.odd_iff.mp s.on',
    Nat.odd_iff.mp s.odd.1,Nat.odd_iff.mp s.ob,one_mul,mul_one] at he
  exact ⟨h.two _,by omega,Nat.odd_iff.mp s.odd.1,s.gap,s.reduced⟩

theorem step_div (h : Trace a b d g) (i : ℕ) :
    2*a (i+1)*g i ∣ a i*(d i)^2 + g i*g (i+1)*a (i+2) := by
  have s := h.step i
  have t := h.step (i+1)
  have hid : a i*(d i)^2 + g i*g (i+1)*a (i+2) =
      (d i+d (i+1))*a (i+1)*g i := by
    calc
      _ = (a i*d i)*d i + g i*g (i+1)*a (i+2) := by ring
      _ = g i*(b (i+1)+g (i+1)*a (i+2))+g i*a (i+1)*d i := by
        rw [s.eq,add_mul,s.eq']
        ring
      _ = _ := by rw [← t.eq]; ring
  rw [hid]
  exact Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (even_iff_two_dvd.mp (s.on'.add_odd t.on')) (dvd_refl _)) (dvd_refl _)

/-- The ordered-pair correction telescopes even if rises are unrestricted. -/
theorem rounded_exact (h : Trace a b d g) (n : ℕ) :
    12 * rounded g n + a n + rebate (a 0) (a 1) ≤
      3*n + a 0 + 3 * excessRise a n + rebate (a n) (a (n+1)) := by
  induction n with
  | zero => simp [rounded,excessRise]
  | succ n ih =>
    have hs := cost_step (legal h n) (legal h (n+1)) (h.step n).on' (step_div h n)
    unfold penalty at hs
    rw [rounded, sum_range_succ, excessRise, sum_range_succ]
    unfold rounded excessRise at ih
    omega

theorem rounded_bound (h : Trace a b d g) (n : ℕ) :
    12 * rounded g n + a n ≤ 3*n + a 0 + 3 * excessRise a n + 12 := by
  have := rounded_exact h n
  have := rebate_le (a n) (a (n+1))
  omega

/-- A prime occurrence lost in the step costs one unit of the rounded price. -/
theorem support_step (h : Trace a b d g) (i : ℕ) :
    (b i).primeFactors.card + (d i).primeFactors.card ≤
      Nat.log 3 (g i) + (b (i+1)).primeFactors.card := by
  have pr := prefixTrace h (i+1)
  have hb := (pr.bpos i (by omega)).ne'
  have hd := (pr.dpos i (Nat.lt_succ_self i)).ne'
  have he := (pr.bpos (i+1) le_rfl).ne'
  have hl : b (i+1) ∣ (b i).lcm (d i) := by
    apply (Nat.factorization_le_iff_dvd he (Nat.lcm_ne_zero hb hd)).mp
    rw [Nat.factorization_lcm hb hd]
    intro p
    rw [Finsupp.sup_apply]
    by_cases hp : p.Prime
    · exact pr.max_step (Nat.lt_succ_self i) hp
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  have ht := OddTrunc.transfer (show 0 < 3 by decide) hb hd (h.step i).eq' hl
  rw [cap_three (h.step i).ob, cap_three (h.step i).on', cap_three (h.step i).odd.2,
    ← pow_add] at ht
  have hlt := ht.trans_lt (Nat.mul_lt_mul_of_pos_right
    (Nat.lt_pow_succ_log_self (by decide : 1 < 3) (g i)) (by positivity))
  rw [← pow_add] at hlt
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt
  omega

theorem rounded_support (h : Trace a b d g) (n : ℕ) :
    (b 0).primeFactors.card + mass d n ≤ rounded g n + (b n).primeFactors.card := by
  induction n with
  | zero => simp [mass,rounded]
  | succ n ih =>
    have := support_step h n
    unfold mass rounded at ih ⊢
    rw [sum_range_succ, sum_range_succ]
    omega

/-- An explicit support inequality valid for every prefix of every surviving orbit. -/
theorem supply (h : Trace a b d g) (n : ℕ) :
    12 * ((b 0).primeFactors.card + mass d n) + a n ≤
      12 * (b n).primeFactors.card + 3*n + a 0 + 3 * excessRise a n + 12 := by
  have := rounded_support h n
  have := rounded_bound h n
  omega

/-- At cutoff Y, the surviving choices are isolated in the sense of Outside.
In particular all of their primes are unique through this horizon. -/
theorem purity (h : Trace a b d g) (n Y : ℕ) (hY : 8 ≤ Y) :
    ∃ E : Finset ℕ, OddGreedy.Source.Outside b d g n Y E ∧
      9*n + a n ≤ 12*((range n \ E).card + Y.primeCounting) +
        a 0 + 3 * excessRise a n + 12 := by
  let E := OddGreedy.Source.marked d g n Y
  refine ⟨E,(prefixTrace h n).marked_outside,?_⟩
  have hm : E.card ≤ Y.primeCounting + rounded g n :=
    (prefixTrace h n).marked_bound (fun i _ => (h.step i).on') hY
  have hc := le_card_sdiff E (range n)
  rw [card_range] at hc
  have := rounded_bound h n
  omega

/-- The number of labels with exactly one distinct prime factor. -/
def powers (d : ℕ → ℕ) (n : ℕ) :=
  ((range n).filter (fun i => (d i).primeFactors.card = 1)).card

/-- Every extra factor above two offsets a prime-power exception. -/
def surplus (d : ℕ → ℕ) (n : ℕ) :=
  ∑ i ∈ range n, ((d i).primeFactors.card - 2)

theorem split_mass (h : Trace a b d g) (n : ℕ) :
    mass d n + powers d n = 2*n + surplus d n := by
  unfold mass powers surplus
  rw [Finset.card_filter, ← sum_add_distrib]
  rw [show 2*n = ∑ _i ∈ range n, (2 : ℕ) by simp [mul_comm], ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hp : 0 < (d i).primeFactors.card :=
    card_pos.mpr (Nat.nonempty_primeFactors.mpr (h.dlarge i))
  split <;> omega

theorem power_pressure (h : Trace a b d g) (n : ℕ) :
    21*n + 12*((b 0).primeFactors.card + surplus d n) + a n ≤
      12*((b n).primeFactors.card + powers d n) + a 0 + 3 * excessRise a n + 12 := by
  have := split_mass h n
  have := supply h n
  omega

/-- The cutoff uses a single horizon. Charges for prime powers and excess
rises can be offset by labels with more than two distinct prime factors. -/
theorem terminate_of_power_pressure (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hm : 6 ≤ m)
    (n : ℕ)
    (test : 12*((B x m n).primeFactors.card + powers (label x m) n) +
      A x m 0 + 3 * excessRise (A x m) n + 12 <
      21*n + 12*((B x m 0).primeFactors.card + surplus (label x m) n) + A x m n) :
    greedyUnitFractionRem {i | Odd i} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨d,g,h⟩ := upstream hx ho bad hm
  rw [label_eq h] at test
  exact (power_pressure h n).not_gt test

lemma excess_zero (hr : ∀ i, a (i+1) ≤ a i + 3) (n : ℕ) : excessRise a n = 0 :=
  sum_eq_zero fun i _ => Nat.sub_eq_zero_of_le (hr i)

/-- With rises at most three, a support budget of (4n+C)/3 requires at
least (5n/12)−O(1) prime powers. Hence even 2n/5 exceptions are allowed
at the tested horizons. -/
theorem terminate_of_two_fifths (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hm : 6 ≤ m)
    (hr : ∀ i, A x m (i+1) ≤ A x m i + 3) {C : ℕ}
    (test : ∀ N : ℕ, ∃ n ≥ N, 3*(B x m n).primeFactors.card ≤ 4*n + C ∧
      5*powers (label x m) n ≤ 2*n + C) :
    greedyUnitFractionRem {i | Odd i} x =ᶠ[atTop] 0 := by
  obtain ⟨n,hn,hs,hp⟩ := test (32*C + 5*A x m 0 + 61)
  apply terminate_of_power_pressure hx ho hm n
  rw [excess_zero hr]
  omega

/-- Simultaneous restrictions on the actual labels and cancellations. -/
theorem upstream_rounded (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hm : 6 ≤ m)
    (bad : ¬ (greedyUnitFractionRem {i | Odd i} x =ᶠ[atTop] 0)) :
    ∃ g, Trace (A x m) (B x m) (label x m) g ∧
      ∀ n, 12 * rounded g n + A x m n ≤
        3*n + A x m 0 + 3 * excessRise (A x m) n + 12 ∧
      (B x m 0).primeFactors.card + mass (label x m) n ≤
        rounded g n + (B x m n).primeFactors.card ∧
      ∀ Y : ℕ, 8 ≤ Y → ∃ E, OddGreedy.Source.Outside (B x m) (label x m) g n Y E ∧
        9*n + A x m n ≤ 12*((range n \ E).card + Y.primeCounting) +
          A x m 0 + 3 * excessRise (A x m) n + 12 := by
  obtain ⟨d,g,h⟩ := upstream hx ho bad hm
  rw [label_eq h]
  exact ⟨g,h,fun n => ⟨rounded_bound h n,rounded_support h n,purity h n⟩⟩

#print axioms prefixTrace
#print axioms legal
#print axioms step_div
#print axioms rounded_exact
#print axioms rounded_bound
#print axioms support_step
#print axioms rounded_support
#print axioms supply
#print axioms purity
#print axioms split_mass
#print axioms power_pressure
#print axioms terminate_of_power_pressure
#print axioms terminate_of_two_fifths
#print axioms upstream_rounded

end OddSynthesis
