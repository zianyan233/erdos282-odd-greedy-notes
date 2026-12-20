import DeepTermination

/-!
# A joint test with arbitrarily many small losses

At the same record we also compare the number of old prime erasures with
the density of wide windows from the unconditional prefix inequality.
-/

open Finset Filter Erdos282 OddAudit OddSynthesis OddGreedy.Four
namespace OddGreedy.Deep
variable {a b d g E : ℕ → ℕ} {p q w u C F H N D Z s T : ℕ} {x : ℚ}

theorem bounded_of_exceptions (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (hD : 0 < D) (hq : 0 < q) (rate : p*D.totient+2*u*D+2*w*D < 2*q*D)
    (base : ∀ j ≥ N, 0 < A x s j → D ∣ B x s j) (mono : Monotone E)
    (adv : Advances (A x s) E p q C N) (pay : Affordable (A x s) E F H N)
    (cost : ∀ n T, N ≤ n → Z ≤ n → n < T → peak (A x s) T = A x s T →
      q*(exceptional (A x s) (B x s) n T w q C Z).card ≤ u*ll (peak (A x s) T)+C) :
    ∃ M, ∀ i, A x s i ≤ M := by
  by_contra hu
  obtain ⟨_,_,h⟩ := upstream hx ho (OddGreedy.Burn.survives hu) hs
  obtain ⟨n,T,hn,zn,nt,rec',many⟩ := many_forced hx hu h hD hq rate
    (fun j hj => base j hj (h.apos j)) mono adv pay Z
  exact many.not_ge (cost n T hn zn nt rec')

theorem terminates_of_exceptions (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (hD : 0 < D) (hq : 0 < q) (rate : p*D.totient+2*u*D+2*w*D < 2*q*D)
    (base : ∀ j ≥ N, 0 < A x s j → D ∣ B x s j) (mono : Monotone E)
    (adv : Advances (A x s) E p q C N) (pay : Affordable (A x s) E F H N)
    (cost : ∀ n T, N ≤ n → Z ≤ n → n < T → peak (A x s) T = A x s T →
      q*(exceptional (A x s) (B x s) n T w q C Z).card ≤ u*ll (peak (A x s) T)+C)
    (runs : Runs (A x s)) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨_,_,h⟩ := upstream hx ho bad hs
  exact runs_unbounded h runs
    (bounded_of_exceptions hx ho hs hD hq rate base mono adv pay cost)

theorem excess_mono (a : ℕ → ℕ) : Monotone (excessRise a) :=
  fun _ _ le => sum_le_sum_of_subset (range_mono le)

theorem excess_step (a : ℕ → ℕ) (i : ℕ) :
    a (i+1) + excessRise a i ≤ a i + 3 + excessRise a (i+1) := by
  unfold excessRise
  rw [sum_range_succ]
  omega

theorem excess_walk (a : ℕ → ℕ) (T : ℕ) : a T ≤ a 0 + 3*T + excessRise a T := by
  induction T with
  | zero => omega
  | succ i ih => have := excess_step a i; omega

theorem excess_advances (h : Trace a b d g) (N C q : ℕ) :
    Advances a (excessRise a) 0 q (C+6*q) N := by
  have pair : Advances a (excessRise a) (2*0) q (2*(3*q)) N := by
    apply of_singles h (excess_mono a)
    intro i _
    have le : a (i+1)-a i ≤ 3+(excessRise a (i+1)-excessRise a i) := by
      have := excess_step a i
      omega
    apply (Nat.mul_le_mul_left q le).trans
    rw [mul_add,mul_comm q 3,zero_mul,zero_add]
  intro j hj oj
  obtain ⟨i,ij,oi,up⟩ := pair j hj oj
  exact ⟨i,ij,oi,by omega⟩

def factor (a : ℕ → ℕ) (r : ℕ) := (58*r+1)*(3*a 0+72)

/-- At a sufficiently late record, a power saving on the excess gives
wide window density as close to 1/58 as desired. -/
theorem window_density (h : Trace a b d g) (r : ℕ)
    (late : factor a r*(F*(a 0+3*factor a r+1)^H) ≤ T)
    (pay : (excessRise a T+1)^(H+1) ≤ F*(a T)^H) :
    r*T ≤ (58*r+1)*(wide a T).card := by
  by_contra! few
  let e := excessRise a T
  let c := factor a r
  have main := bound h T
  have short : T < c*(e+1) := by
    change T ≤ 3*a 0+30+58*(wide a T).card+42*e at main
    have aux : T < (58*r+1)*(3*a 0+30+42*e) := by
      have := Nat.mul_le_mul_left (58*r+1) main
      linarith only [this,few]
    unfold c factor
    rw [mul_assoc]
    exact aux.trans_le (Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (a 0*e)]))
  have small : a T ≤ (a 0+3*c+1)*(e+1) := by
    have le : a T ≤ a 0+3*T+e := excess_walk a T
    nlinarith only [le,short,Nat.zero_le (a 0*e)]
  have price : e+1 ≤ F*(a 0+3*c+1)^H := by
    have mid := pay.trans (Nat.mul_le_mul_left F (Nat.pow_le_pow_left small H))
    rw [pow_succ',mul_pow,← mul_assoc] at mid
    exact Nat.le_of_mul_le_mul_right mid (by positivity)
  exact short.not_ge ((Nat.mul_le_mul_left c price).trans late)

/-- An unconditional alternative for every unbounded survivor, at
arbitrarily late visits to the running maximum. -/
theorem joint (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (hu : ¬ ∃ M, ∀ i, A x s i ≤ M) (rate : u+w < q) (F H C r Z : ℕ) :
    let a := A x s
    ∃ T ≥ Z, peak a T = a T ∧
      (F*(a T)^H < (excessRise a T+1)^(H+1) ∨
       (r*T ≤ (58*r+1)*(wide a T).card ∧
         ∃ n ≥ Z, n < T ∧ u*ll (a T)+C <
           q*(exceptional a (B x s) n T w q C Z).card)) := by
  intro a
  obtain ⟨_,_,h⟩ := upstream hx ho (OddGreedy.Burn.survives hu) hs
  let N := Z + factor a r*(F*(a 0+3*factor a r+1)^H)
  by_cases pay : Affordable a (excessRise a) F H N
  · have rate' : 0*Nat.totient 1+2*u*1+2*w*1 < 2*q*1 := by omega
    obtain ⟨n,T,hn,zn,nt,rec',many⟩ := many_forced hx hu h (by decide : 0 < 1) (by omega)
      rate' (fun _ _ => one_dvd _) (excess_mono a) (excess_advances h N C q) pay Z
    have pc := pay T (hn.trans nt.le) rec'
    rw [rec'] at pc
    refine ⟨T,zn.trans nt.le,rec',Or.inr ⟨window_density h r (by unfold N a at hn; omega) pc,
      n,zn,nt,?_⟩⟩
    have sub : exceptional a (B x s) n T w q (C+6*q) Z ⊆
        exceptional a (B x s) n T w q C Z := by
      intro y hy
      obtain ⟨mem,zy,price⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem,zy,by omega⟩
    have count := many.trans_le (Nat.mul_le_mul_left q (card_le_card sub))
    rw [rec'] at count
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ _) _) count
  unfold Affordable at pay
  push Not at pay
  obtain ⟨T,nt,rec',big⟩ := pay
  rw [rec'] at big
  exact ⟨T,by unfold N at nt; omega,rec',Or.inl big⟩

/-- In the fixed-cap-three case the excess alternative vanishes. -/
theorem three (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (hu : ¬ ∃ M, ∀ i, A x s i ≤ M)
    (rise : ∀ i, A x s (i+1) ≤ A x s i+3) (rate : u+w < q) (C r Z : ℕ) :
    let a := A x s
    ∃ n ≥ Z, ∃ T > n, peak a T = a T ∧
      r*T ≤ (58*r+1)*(wide a T).card ∧
      u*ll (a T)+C < q*(exceptional a (B x s) n T w q C Z).card := by
  intro a
  obtain ⟨T,_,rec',big|⟨cnt,n,hn,nt,price⟩⟩ := joint hx ho hs hu rate 1 0 C r Z
  · simp [excess_zero rise] at big
  exact ⟨n,hn,T,nt,rec',cnt,price⟩

end OddGreedy.Deep
