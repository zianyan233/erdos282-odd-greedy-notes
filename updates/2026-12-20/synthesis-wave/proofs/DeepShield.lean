import DeepPrefix
import DeepSupply

/-!
# Protecting a selected set only up to its first required crossing

These estimates allow any number of prime losses outside the chosen band.
-/

open Finset OddAudit OddAudit.GeminiLogLog OddSynthesis OddGreedy.Pressure
namespace OddGreedy.Deep
variable {a b d g E : ℕ → ℕ} {D q w C N n R T k : ℕ}

/-- Price only the largest disappearing prime on each transition. -/
def LossBound (a b : ℕ → ℕ) (w q C N : ℕ) : Prop :=
  ∀ i ≥ N, ∀ y : ℕ, y.Prime → y ∣ b i → ¬ y ∣ b (i+1) →
    q*ll y ≤ w*ll (peak a i)+C

theorem protect (loss : LossBound a b w q C N) (late : N ≤ n) {y : ℕ}
    (pp : y.Prime) (dv : y ∣ b n) (high : w*ll (peak a T)+C < q*ll y) :
    ∀ j, n ≤ j → j ≤ T → y ∣ b j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ => dv
  | succ j hj ih =>
    intro ht
    by_contra gone
    have cap := loss j (late.trans hj) y pp (ih (by omega)) gone
    exact high.not_ge (cap.trans (Nat.add_le_add_right (Nat.mul_le_mul_left w
      (ll_mono (peak_mono a (show j ≤ T by omega)))) C))

theorem loss_floor (h : Trace a b d g) {y i : ℕ} (pp : y.Prime)
    (dv : y ∣ b i) (gone : ¬ y ∣ b (i+1)) : y ≤ a i / a (i+1) := by
  have pr := prefixTrace h (i+1)
  have hv := (pp.dvd_iff_one_le_factorization (pr.bpos i (by omega)).ne').mp dv
  have hz := mt (pp.dvd_iff_one_le_factorization (pr.bpos _ le_rfl).ne').mpr gone
  have hc := Budget.loss_price pr (Nat.lt_succ_self i) pp hv (by omega)
  have sq : y^2 ∣ g i :=
    (pp.pow_dvd_iff_le_factorization (h.gpos i).ne').mpr (by omega)
  have le : 2*y ≤ g i := by
    apply le_trans _ (Nat.le_of_dvd (h.gpos i) sq)
    rw [pow_two]
    exact Nat.mul_le_mul_right _ pp.two_le
  have step := (Nat.mul_le_mul_right (a (i+1)) le).trans_lt (h.step i).gap
  rw [mul_assoc] at step
  exact (Nat.le_div_iff_mul_le (h.apos _)).mpr (Nat.le_of_mul_le_mul_left step.le (by decide))

theorem loss_of_ratios (h : Trace a b d g)
    (floor' : ∀ i ≥ N, q*ll (a i / a (i+1)) ≤ w*ll (peak a i)+C) :
    LossBound a b w q C N :=
  fun i hi _ pp dv gone =>
    (Nat.mul_le_mul_left q (ll_mono (loss_floor h pp dv gone))).trans (floor' i hi)

theorem shield (h : Trace a b d g) (time : n ≤ T)
    (hD : 0 < D) (base : ∀ j, n ≤ j → j ≤ T → D ∣ b j)
    {S : Finset ℕ} (size : k*D.totient ≤ S.card)
    (good : ∀ y ∈ S, y.Prime ∧ ¬ y ∣ D ∧ ∀ j, n ≤ j → j ≤ T → y ∣ b j)
    (period : D*(∏ y ∈ S, y) ≤ R) (small : ∀ {j}, j ≤ n → a j < R)
    (mono : Monotone E)
    (jump : ∀ j, n+2 ≤ j → j ≤ T → a j % 2 = 1 →
      ∃ i < j, a i % 2 = 1 ∧ a j ≤ a i + 2*(k*D) + (E j - E i)) :
    a T < 16*R^2*(E T+1) := by
  let P := D*(∏ y ∈ S, y)
  have pos : 0 < P := Nat.mul_pos hD (prod_pos fun y hy => (good y hy).1.pos)
  have sub : S ⊆ (b n).primeFactors := fun y hy => Nat.mem_primeFactors.mpr
    ⟨(good y hy).1,(good y hy).2.2 _ le_rfl time,((h.apos n).trans (h.proper n)).ne'⟩
  have dvd : (∏ y ∈ S, y) ∣ b n :=
    (prod_dvd_prod_of_subset _ _ (fun y => y) sub).trans (Nat.prod_primeFactors_dvd _)
  have odd : Odd P := ((h.step n).ob.of_dvd_nat (base n le_rfl time)).mul
    ((h.step n).ob.of_dvd_nat dvd)
  obtain ⟨z,hz,div⟩ := fill D _ S ((uncovered hD k).trans size)
    (fun y hy => ⟨(good y hy).1,(good y hy).2.1⟩)
  apply moving h pos (Nat.odd_iff.mp odd) period (Nat.mod_lt z pos) small _ mono jump
  intro r hr
  have mv (y) (pd : y ∣ P) : y ∣ z % P+r ↔ y ∣ z+r :=
    ((show z % P ≡ z [MOD P] by simp [Nat.ModEq]).add_right r).dvd_iff pd
  by_cases cop : D.Coprime r
  · obtain ⟨y,hy,yd⟩ := div r (mem_filter.mpr ⟨mem_range.mpr hr,cop⟩)
    have yp : y ∣ P := dvd_mul_of_dvd_right (dvd_prod_of_mem _ hy) D
    exact ⟨y,(good y hy).1,(mv y yp).mpr yd,yp,(good y hy).2.2⟩
  obtain ⟨y,pp,pd⟩ := Nat.exists_prime_and_dvd (Nat.coprime_iff_gcd_eq_one.not.mp cop)
  have dd := pd.trans (Nat.gcd_dvd_left D r)
  have yp : y ∣ P := dvd_mul_of_dvd_left dd _
  exact ⟨y,pp,(mv y yp).mpr (dvd_add (dd.trans hz) (pd.trans (Nat.gcd_dvd_right D r))),
    yp,fun j hj ht => dd.trans (base j hj ht)⟩

end OddGreedy.Deep
