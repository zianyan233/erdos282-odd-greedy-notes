import DeepBand

/-!
# A polynomial bound up to a cut

The cumulative budget is only evaluated at an index attaining the maximum.
There is no growth restriction on the even subsequence beyond the trace gap.
-/

open Finset OddAudit OddAudit.GeminiLogLog
namespace OddGreedy.Deep
variable {a b d g E : ℕ → ℕ} {N p q C F H n t R : ℕ}

theorem peak_scale (h : Trace a b d g) (n : ℕ) :
    ll (peak a n) ≤ n+(Nat.log 2 (b 0+1)+3) := by
  have hh : peak a n ≤ scale b n := peak_le fun _ hj => (before h hj).le
  have hb := trace_b_ge_three h 0
  have pos : 0 < scale b n := by unfold scale; positivity
  exact (double_log_bound (show 3 ≤ b 0+1 by omega)
    (show peak a n < 4*scale b n by omega)).le

theorem walk (h : Trace a b d g) (hq : 0 < q) (mono : Monotone E)
    (adv : Advances a E p q C N) (step : p*ll (peak a n)+C ≤ R)
    {T : ℕ} (ht : T ≤ n) :
    a T ≤ (4*scale b N+2*(n*R)+2)*(E T+1) := by
  let X := scale b N
  have early (j) (hj : j ≤ N+1) : a j < 2*X := by
    rcases le_or_gt j N with le|gt
    · have hh : a j < X := before h le
      omega
    have hh : a N < X := before h le_rfl
    rw [show j = N+1 by omega]
    have := twice h N
    omega
  have bound (j) : j ≤ n → a j % 2 = 1 → a j ≤ 2*X+j*R+E j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro jn oj
      rcases le_or_gt j (N+1) with le|gt
      · have := early j le
        omega
      obtain ⟨i,ij,oi,up⟩ := adv j gt oj
      have cap := (Nat.add_le_add_right
        (Nat.mul_le_mul_left p (ll_mono (peak_mono a jn))) C).trans step
      have big : R ≤ q*R := Nat.le_mul_of_pos_left _ hq
      have jump : a j-a i ≤ R+(E j-E i) := by
        apply Nat.le_of_mul_le_mul_left _ hq
        rw [mul_add]
        omega
      have prev := ih i ij (ij.le.trans jn) oi
      have ec := mono ij.le
      have room := Nat.mul_le_mul_right R ij
      rw [Nat.succ_mul] at room
      omega
  have top : a T ≤ 4*X+2*(n*R)+2*E T := by
    by_cases le : T ≤ N+1
    · have := early T le
      omega
    by_cases ot : a T % 2 = 1
    · have := bound T ht ot
      have := Nat.mul_le_mul_right R ht
      omega
    have alt := parity_alt h (T-1)
    have up := twice h (T-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ T)] at alt up
    have := bound (T-1) (by omega) (by omega)
    have := Nat.mul_le_mul_right R (show T-1 ≤ n by omega)
    have := mono (show T-1 ≤ T by omega)
    omega
  apply top.trans
  change _ ≤ (4*X+2*(n*R)+2)*(E T+1)
  rw [mul_add,mul_one]
  have := Nat.mul_le_mul_right (E T) (show 2 ≤ 4*X+2*(n*R)+2 by omega)
  omega

theorem power_pay {y e : ℕ} (pos : 0 < y)
    (up : y ≤ R*(e+1)) (pay : (e+1)^(H+1) ≤ F*y^H) : y ≤ R^(H+1)*F := by
  have hh := Nat.pow_le_pow_left up (H+1)
  rw [pow_succ' y,mul_pow] at hh
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos H)
  rw [mul_assoc]
  exact hh.trans (Nat.mul_le_mul_left _ pay)

theorem prefix_bound (h : Trace a b d g) (hq : 0 < q) (mono : Monotone E)
    (adv : Advances a E p q C N) (pay : Affordable a E F H N)
    (ht : 8+scale b N+p+C+F+(Nat.log 2 (b 0+1)+3) ≤ t)
    (hn : n ≤ t^2) :
    peak a n ≤ t^(9*(H+1)) := by
  have tpos : 0 < t := by omega
  have t₂ : t ≤ t^2 := Nat.le_self_pow (by decide) t
  have t₃ : t^2 ≤ t^3 := Nat.pow_le_pow_right tpos (by decide)
  have t₆ : t ≤ t^6 := Nat.le_self_pow (by decide) t
  have step : p*ll (peak a n)+C ≤ t^4 := by
    have le := peak_scale h n
    have up := Nat.mul_le_mul (show p ≤ t by omega)
      (show ll (peak a n) ≤ t^2+t^2 by omega)
    have big := Nat.mul_le_mul_right (t^3) (show 3 ≤ t by omega)
    rw [show t*(t^2+t^2) = 2*t^3 by ring] at up
    rw [← pow_succ',show 3+1 = (4:ℕ) by decide] at big
    omega
  have coeff : 4*scale b N+2*(n*t^4)+2 ≤ t^8 := by
    have up := Nat.mul_le_mul_right (t^4) hn
    rw [← pow_add] at up
    have big := Nat.mul_le_mul_left (t^6) (show 8 ≤ t^2 by omega)
    rw [← pow_add] at big
    norm_num at up big
    omega
  obtain ⟨T,mem,best⟩ := exists_max_image (range (n+1)) a (nonempty_range_iff.mpr (by omega))
  have tn : T ≤ n := Nat.le_of_lt_succ (mem_range.mp mem)
  have last : peak a n ≤ a T := peak_le fun i hi => best i (mem_range.mpr (by omega))
  apply last.trans
  rcases lt_or_ge T N with early|late
  · exact ((before h early.le).le.trans (show scale b N ≤ t by omega)).trans
      (Nat.le_self_pow (by omega) t)
  have eq : peak a T = a T := le_antisymm ((peak_mono a tn).trans last) (to_peak a le_rfl)
  have paid := pay T late eq
  rw [eq] at paid
  have up := walk h hq mono adv step tn
  apply (power_pay (h.apos T) up paid).trans
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left coeff (H+1)) (show F ≤ t by omega)).trans
  rw [← pow_mul,← pow_succ]
  exact Nat.pow_le_pow_right tpos (by omega)

end OddGreedy.Deep
