import Legality

/-!
# Exact second-order poles on all five returns

After a division at a regular prime, the scaled second numerator vanishes
modulo p. Only a short suffix is needed to find its next nonzero digit.
The finite check keeps the first and second derivatives coupled.
-/
namespace OddGreedy.PowerTest.Jets
open Box42 Returns Finset Sieve
noncomputable section
set_option maxHeartbeats 2200000

def prime (r : ℕ) := [11,5,13,23,37][r]!
def start (r : ℕ) := [6,7,5,5,4][r]!
def order (r : ℕ) := [2,4,1,2,2][r]!
def defect (r : ℕ) := if r = 4 then 1 else 0
def ratios (r : ℕ) : List ℕ := [[5],[4],[9],[9],[30,22]][r]!

def core (r : ℕ) (b : ℕ → ℕ) (n : ℕ) :=
  slope r b n * secondNum r b n + firstNum r b n ^ 2

/-- Local coordinates (value, first numerator, second numerator), normalized
at the input to the suffix by the first numerator and its square. -/
def run (r p s x : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (x,1,0)
  | k+1 =>
    let t := run r p s x k
    let a := cycle r (s+k)
    let c := cycle r (s+k+1)
    let u := 2*t.1+c
    (inverse p a 1 * (t.1*(t.1+c)) % p, t.2.1*u % p, a*(u*t.2.2+t.2.1^2) % p)

def finish (r p s x : ℕ) :=
  let t := run r p s x (7-s)
  let u := 2*t.1+cycle r 8
  (ratios r).any fun v => decide (¬ p ∣ v ∧
    u*t.2.2+t.2.1^2 ≡ v*(t.2.1*u)^2 [MOD p])

variable {r j x p s : ℕ} {b : ℕ → ℕ}

set_option maxHeartbeats 0 in
lemma certificate (hr : r < 5) :
    let p := prime r
    let s := start r
    p.Prime ∧ p ∈ regularPrimes r ∧ p ∣ modulus r ∧ 1 ≤ s ∧ s ≤ 7 ∧ p ∣ cycle r (s-1) ∧
    padicValNat p (leading r 8) = order r ∧ padicValNat p (cycle r 7) = defect r ∧
    every (fun k => decide (inverse p (cycle r (s+k)) 1 * cycle r (s+k) ≡ 1 [MOD p])) (7-s) = true ∧
    every (fun y => !(probe r p s p y 16) || finish r p s y) p = true := by
  interval_cases r <;> decide +kernel

lemma run_correct (h : Path (cycle r) b) (hs : 1 ≤ s) (hd : p ∣ cycle r (s-1))
    (hi : every (fun k => decide (inverse p (cycle r (s+k)) 1 * cycle r (s+k) ≡ 1 [MOD p]))
      (7-s) = true)
    (hx : b (8*j+s) ≡ x [MOD p]) (k : ℕ) (hk : k ≤ 7-s) :
    let t := run r p s x k
    let n := 8*j+(s+k)
    let u := firstNum r b (8*j+s)
    b n ≡ t.1 [MOD p] ∧ firstNum r b n ≡ u*t.2.1 [MOD p] ∧
      secondNum r b n ≡ u^2*t.2.2 [MOD p] := by
  induction k with
  | zero =>
    simp only [run,add_zero,mul_one,mul_zero]
    refine ⟨hx,Nat.ModEq.refl _,Nat.modEq_zero_iff_dvd.mpr ?_⟩
    rw [show 8*j+s = 8*j+(s-1)+1 by omega,secondNum,Box42.phase]
    exact dvd_mul_of_dvd_left hd _
  | succ k ih =>
    obtain ⟨hb,hn,hm⟩ := ih (by omega)
    let n := 8*j+(s+k)
    let t := run r p s x k
    let u := firstNum r b (8*j+s)
    let a := cycle r (s+k)
    let c := cycle r (s+k+1)
    let v := inverse p a 1
    have ha : v*a ≡ 1 [MOD p] := of_decide_eq_true (every_iff.mp hi k hk)
    have he : slope r b n ≡ 2*t.1+c [MOD p] := by
      rw [slope,show cycle r (n+1) = c by unfold n c; rw [Nat.add_assoc,Box42.phase]]
      exact (hb.mul_left 2).add_right _
    have hl : a*b (n+1) = b n*(b n+c) := by
      unfold n c a
      rw [Nat.add_assoc (8*j),pathLaw h]
    simp only [run,Nat.add_succ]
    refine ⟨?_,?_,?_⟩
    · apply Nat.ModEq.trans _ (Nat.mod_modEq _ p).symm
      calc
        b (n+1) = 1*b (n+1) := (one_mul _).symm
        _ ≡ v*a*b (n+1) [MOD p] := ha.symm.mul_right _
        _ ≡ v * (t.1*(t.1+c)) [MOD p] := by
          rw [mul_assoc,hl]
          exact (hb.mul (hb.add_right _)).mul_left _
    · rw [first_step]
      apply (hn.mul he).trans
      rw [mul_assoc]
      exact (Nat.mod_modEq _ p).symm.mul_left _
    · rw [secondNum,Box42.phase]
      apply (((he.mul hm).add (hn.pow 2)).mul_left _).trans
      apply Nat.ModEq.trans _ ((Nat.mod_modEq _ p).symm.mul_left _)
      unfold Nat.ModEq
      congr 1
      ring

/-- The numerator of H after cancelling the last letter is a fixed
nonzero multiple of N² modulo p, up to two possibilities in cycle 4. -/
theorem ratio_lock (hr : r < 5) (h : Path (cycle r) b) (j : ℕ) :
    ∃ v ∈ ratios r, ¬prime r ∣ v ∧
      core r b (8*j+7) ≡ v * firstNum r b (8*(j+1))^2 [MOD prime r] := by
  obtain ⟨hp,_,hd,hs,hs',ha,_,_,hi,hc⟩ := certificate hr
  let p := prime r
  let s := start r
  let x := b (8*j+s)%p
  have hh := every_iff.mp hc x (Nat.mod_lt _ hp.pos)
  have hv : probe r p s p x 16 = true := pathProbe hr h hp hd j s _ _
  change (!(probe r p s p x 16) || finish r p s x) = true at hh
  simp only [hv,Bool.not_true,Bool.false_or,finish,List.any_eq_true,decide_eq_true_eq] at hh
  obtain ⟨v,hm,hn,he⟩ := hh
  refine ⟨v,hm,hn,?_⟩
  have ht := run_correct h hs ha hi (j := j) (x := x) (Nat.mod_modEq _ _).symm (7-s) le_rfl
  dsimp only at ht
  rw [Nat.add_sub_of_le hs'] at ht
  obtain ⟨hb,h₁,h₂⟩ := ht
  have hu : slope r b (8*j+7) ≡ 2*(run r p s x (7-s)).1+cycle r 8 [MOD p] := by
    rw [slope,Nat.add_assoc,Box42.phase]
    exact (hb.mul_left 2).add_right _
  rw [core,Nat.mul_succ,show 8*j+8 = 8*j+7+1 by omega,first_step r b (8*j+7)]
  apply ((hu.mul h₂).add (h₁.pow 2)).trans
  apply Nat.ModEq.trans _ (((h₁.mul hu).pow 2).mul_left v).symm
  convert he.mul_left (firstNum r b (8*j+s)^2) using 1 <;> unfold s p <;> ring

lemma unit_first (hr : r < 5) (h : Path (cycle r) b) (n : ℕ) :
    ¬prime r ∣ firstNum r b n := by
  obtain ⟨hp,hm,_⟩ := certificate hr
  exact hp.coprime_iff_not_dvd.mp ((regular_unit hr h n).symm.of_dvd_left (List.dvd_prod hm))

lemma unit_core (hr : r < 5) (h : Path (cycle r) b) (j : ℕ) :
    ¬prime r ∣ core r b (8*j+7) := by
  have hp := (certificate hr).1
  obtain ⟨v,_,hv,he⟩ := ratio_lock hr h j
  exact fun hd => hp.coprime_iff_not_dvd.mp ((hp.coprime_iff_not_dvd.mpr hv).mul_right
    ((hp.coprime_iff_not_dvd.mpr (unit_first hr h _)).pow_right _)) ((he.dvd_iff dvd_rfl).mp hd)

lemma val_den {m n : ℕ} [Fact p.Prime] (hn : 0 < n) (hm : ¬p ∣ m) :
    padicValNat p ((m:ℚ)/n).den = padicValNat p n := by
  rw [den_frac _ hn,padicValNat.div_of_dvd (Nat.gcd_dvd_right _ _),
    padicValNat.eq_zero_of_not_dvd (fun h => hm (h.trans (Nat.gcd_dvd_left _ _))),Nat.sub_zero]

lemma second_fraction (hr : r < 5) (h : Path (cycle r) b) (j : ℕ) :
    second r (8*(j+1)) (b 0) =
      (core r b (8*j+7):ℚ) / ↑(leading r (8*j+7)*leading r (8*(j+1))) := by
  rw [(fractions hr (orbit hr rfl h.law) _).2, Nat.mul_succ,
    show 8*j+8 = 8*j+7+1 by omega,secondNum,leading]
  have ha : (cycle r (8*j+7):ℚ) ≠ 0 := by exact_mod_cast ((properties r hr).1.pos _).ne'
  simp only [core,Nat.cast_mul,Nat.cast_add,Nat.cast_pow]
  field_simp

/-- At p = 11, 5, 13, 23, 37 respectively. The exact subtraction at 37
comes from the final letter, which divides the scaled second numerator. -/
theorem double_pole (hr : r < 5) (h : Path (cycle r) b) (j : ℕ) :
    padicValNat (prime r) (tangent r (8*(j+1)) (b 0)).den = (j+1)*order r ∧
    padicValNat (prime r) (second r (8*(j+1)) (b 0)).den + defect r = 2*((j+1)*order r) := by
  obtain ⟨hp,_,_,_,_,_,ho,hd,_⟩ := certificate hr
  let : Fact (prime r).Prime := ⟨hp⟩
  have hv : padicValNat (prime r) (leading r (8*(j+1))) = (j+1)*order r := by
    have hh := period_product id r (j+1)
    simp only [id_eq,← leading_prod] at hh
    rw [hh,padicValNat.pow,ho]
  rw [(fractions hr (orbit hr rfl h.law) _).1,second_fraction hr h,
    val_den (leading_pos hr _) (unit_first hr h _),
    val_den (Nat.mul_pos (leading_pos hr _) (leading_pos hr _)) (unit_core hr h j),
    padicValNat.mul (leading_pos hr _).ne' (leading_pos hr _).ne',hv]
  rw [Nat.mul_succ,show 8*j+8 = 8*j+7+1 by omega,leading,Box42.phase,
    padicValNat.mul (leading_pos hr _).ne' ((properties _ hr).1.pos 7).ne',hd] at hv
  omega

end
end OddGreedy.PowerTest.Jets
