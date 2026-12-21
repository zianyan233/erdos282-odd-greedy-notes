import Measures
import Local

/-! Extended from ref-lane1-cycles. -/

/- # Large factors which avoid every witness on each of the five cycles -/

namespace OddGreedy.PowerTest.Returns
open Box42 OddGreedy.PowerTest.Dyadic
open Outside (avoid strip obstacles obstacle_size slack)
set_option maxHeartbeats 1400000
variable {r : ℕ} {b : ℕ → ℕ}

lemma compare (hr : r < 5) (h : Chain (cycle r) b) {i j t : ℕ} (ht : t.Coprime (modulus r))
    (he : point b i ≡ point b j [MOD t]) (k : ℕ) :
    b (8*i+k) ≡ b (8*j+k) [MOD t] := by
  induction k with
  | zero => exact he
  | succ k ih =>
    apply Nat.ModEq.cancel_left_of_coprime (ht.of_dvd_right (letter_dvd hr k)).gcd_eq_one
    rw [law h,law h]
    exact ih.mul (ih.add_right _)

/-- A factor prime to the first return and to the symbol primes stays prime to every
denominator, even beyond the two returns defining it. -/
lemma permanent (hr : r < 5) (h : Chain (cycle r) b) {i l t : ℕ} (hl : 0 < l)
    (ht : t.Coprime (modulus r)) (hi : t.Coprime (point b i))
    (he : point b i ≡ point b (i+l) [MOD t]) (n : ℕ) : t.Coprime (b n) := by
  have hs (m : ℕ) : point b i ≡ b (8*i+8*l*m) [MOD t] := by
    induction m with
    | zero => simpa [point] using (Nat.ModEq.refl (n := t) (point b i))
    | succ m ih =>
      apply ih.trans
      rw [Nat.mul_succ,show 8*i+(8*l*m+8*l) = 8*(i+l)+8*l*m by ring]
      exact compare hr h ht he _
  have hh : t.Coprime (b (8*i+8*l*n)) :=
    Nat.Coprime.symm (Nat.coprime_iff_gcd_eq_one.mpr ((hs n).gcd_eq.symm.trans hi.symm.gcd_eq_one))
  exact hh.of_dvd_right (divides hr h (by
    have := Nat.le_mul_of_pos_left n (show 0 < 8*l by omega)
    omega))

/-- Any family of distinct earlier indices works if S contains the
prime divisors of the constants and all lags. -/
lemma select {I : Type} [Fintype I] (hr : r < 5) (h : Chain (cycle r) b) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hs : S.card < Fintype.card I)
    {n l : ℕ} (i : I → ℕ) (hi : Function.Injective i) (hil : ∀ j, i j ≤ l)
    (hin : ∀ j, i j < n)
    (hpr : ∀ j (p : ℕ), p.Prime → p ∣ modulus r*mass r*(n-i j) → p ∈ S) :
    ∃ j, ∃ t : ℕ, 0 < t ∧ (∀ p ∈ S, ¬ p ∣ t) ∧ t.Coprime (modulus r) ∧
      (∀ k, t.Coprime (b k)) ∧ t ∣ point b n - point b (i j) ∧
      point b n ≤ point b l^3 * (286 * point b l)^S.card * t := by
  let lag (j : I) := n - i j
  let L := point b l
  let x (j : I) := point b (i j)
  have ht (j) : i j + lag j = n := Nat.add_sub_of_le (hin j).le
  have hp (j) : 0 < lag j := Nat.sub_pos_of_lt (hin j)
  have hx (j) : x j ≤ L := (increasing hr h).monotone (hil j)
  have hex (j) : ∃ w, point b n = x j + x j^2*w ∧
      cycle r 0 ^ 2 * (weight r 0 * w) ≡ mass r*lag j [MOD x j] := by
    simpa only [ht] using turns hr h (i j) (lag j)
  choose w hw hres using hex
  obtain ⟨j,hj⟩ := avoid S hs x (fun j => 286*w j) ((increasing hr h).injective.comp hi)
    (y := point b n) hx (fun j => by rw [hw j]; ring)
  have hlt : x j < point b n := (increasing hr h) (hin j)
  have hw' : 0 < w j := by
    by_contra! h₀
    have he := hw j
    rw [Nat.eq_zero_of_le_zero h₀,mul_zero] at he
    omega
  obtain ⟨t,htw,hout,hsize⟩ := strip S hS hw'
    (fun p hp k hk => hj p hp k (dvd_mul_of_dvd_right hk 286))
  have ht' : 0 < t := Nat.pos_of_dvd_of_pos htw hw'
  have cop : t.Coprime (modulus r*(mass r*lag j)) := by
    rw [← mul_assoc]
    by_contra hh
    obtain ⟨p,hp',h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    exact hout p (hpr j p hp' h₂) h₁
  obtain ⟨hu,hf⟩ := Nat.coprime_mul_iff_right.mp cop
  have hcop : t.Coprime (x j) := by
    by_contra hh'
    obtain ⟨p,hp',h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh'
    have hm := ((hres j).dvd_iff h₂).mp (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (h₁.trans htw) _) _)
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp',h₁,hm⟩ hf
  have heq : x j ≡ point b n [MOD t] := by
    rw [hw j]
    exact (show x j ≡ x j + 0 [MOD t] by simp [Nat.ModEq]).trans
      ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right htw (x j^2))).symm.add_left _)
  have hper := permanent hr h (hp j) hu hcop (by rw [ht]; exact heq)
  refine ⟨j,t,ht',hout,hu,hper,(Nat.modEq_iff_dvd' hlt.le).mp heq,?_⟩
  have hb : 286 ≤ L := margin hr h _
  have hm : 1 ≤ (286*L)^S.card*t := Nat.mul_pos (by positivity) ht'
  have hy := Nat.mul_le_mul (Nat.pow_le_pow_left (hx j) 2) hsize
  have hz : L ≤ L^2*((286*L)^S.card*t) :=
    (show L ≤ L^2 by nlinarith).trans (Nat.le_mul_of_pos_right _ hm)
  have heq : point b n ≤ L^2*((286*L)^S.card*t) + L^2*((286*L)^S.card*t) := by
    rw [hw j]
    exact Nat.add_le_add ((hx j).trans hz) hy
  rw [← two_mul] at heq
  change point b n ≤ L^3*(286*L)^S.card*t
  rw [mul_assoc,pow_succ',mul_assoc]
  exact heq.trans (Nat.mul_le_mul_right _ (by omega))

lemma square_step (hr : r < 5) (h : Chain (cycle r) b) (i : ℕ) :
    point b i ^ 2 ≤ point b (i+1) := by
  obtain ⟨w,hw,_⟩ := turns hr h i 1
  have hx := increasing hr h (Nat.lt_succ_self i)
  have hp : 0 < w := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero,add_zero] at hw
    exact hx.ne hw.symm
  rw [hw]
  exact (Nat.le_mul_of_pos_right _ hp).trans (Nat.le_add_left _ _)

lemma grow_gap (hr : r < 5) (h : Chain (cycle r) b) (i k : ℕ) :
    point b i ^ (2^k) ≤ point b (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (2:ℕ) k,pow_mul,← Nat.add_assoc]
    exact (Nat.pow_le_pow_left ih _).trans (square_step hr h _)

/-- Only one prime above 512 per noninitial mass is needed. -/
def extras (r : ℕ) : Finset ℕ :=
  {if r = 1 then 32429 else if r = 2 then 252335059 else if r = 3 then 9403 else 91811}

lemma obstacle_primes (hr : r < 5) {n : ℕ} (hn : 512 ≤ n) (D : Finset ℕ) {j : ℕ} (hj : j < n)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ modulus r*mass r*(n-j)) :
    p ∈ obstacles n (D ∪ extras r) := by
  have hmem (h : p ≤ n) : p ∈ obstacles n (D ∪ extras r) :=
    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩)
  have small (m) (hm : 0 < m) (hl : m ≤ 512) (hd : p ∣ m) :=
    hmem ((Nat.le_of_dvd hm hd).trans (hl.trans hn))
  rcases hp.dvd_mul.mp hd with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · have hd : modulus r ∣ 32*27*25*77*221*437*29*37 := by interval_cases r <;> decide +kernel
      have hv := h.trans hd
      simp only [hp.dvd_mul] at hv
      rcases hv with ((((((hh|hh)|hh)|hh)|hh)|hh)|hh)|hh
      all_goals exact small _ (by decide) (by decide) hh
    let z := if r = 1 then 32429 else if r = 2 then 252335059 else if r = 3 then 9403 else 91811
    have he : mass r ∣ 8*9*271*31*7*193*101*z := by unfold z; interval_cases r <;> decide +kernel
    have hv := h.trans he
    simp only [hp.dvd_mul] at hv
    rcases hv with ((((((hh|hh)|hh)|hh)|hh)|hh)|hh)|hh
    all_goals try exact small _ (by decide) (by decide) hh
    · have hz : z.Prime := by unfold z; split_ifs <;> norm_num
      have heq := (Nat.prime_dvd_prime_iff_eq hp hz).mp hh
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _
        (Finset.mem_singleton.mpr heq),hp⟩)
  exact hmem ((Nat.le_of_dvd (Nat.sub_pos_of_lt hj) h).trans (Nat.sub_le _ _))

/-- At endpoint n, even after excluding all primes up to n and any
additional n/4 primes, there is a large permanent divisor. -/
theorem wide_factor (hr : r < 5) (h : Chain (cycle r) b) (n : ℕ) (hn : 512 ≤ n)
    (D : Finset ℕ) (hD : D.card ≤ n/4) :
    ∃ i ≤ n/2+2+n/4, ∃ t : ℕ, 1 < t ∧ (∀ p : ℕ, p.Prime → p ∣ t → n < p ∧ p ∉ D) ∧
      t.Coprime (modulus r) ∧ (∀ k, t.Coprime (b k)) ∧ t ∣ point b n - point b i ∧
      point b n ^ n ≤ t^(n+1) := by
  let S := obstacles n (D ∪ extras r)
  let s := S.card
  have hs : s ≤ n/2+2+n/4 := by
    have h₁ := obstacle_size n (D ∪ extras r)
    have h₂ := Finset.card_union_le D (extras r)
    have h₃ : (extras r).card = 1 := Finset.card_singleton _
    unfold s S
    omega
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime := by
    rcases Finset.mem_union.mp hp with h|h <;> exact (Finset.mem_filter.mp h).2
  let I := Fin (s+1)
  have hi (j : I) : j.val ≤ s := Nat.le_of_lt_succ j.isLt
  have hj (j : I) : j.val < n := by have := hi j; omega
  obtain ⟨j,t,ht,ho,hc,hp,hv,he⟩ := select hr h S hprime (by simp [I,s])
    (fun j : I => j.val) Fin.val_injective hi hj (fun j => obstacle_primes hr hn D (hj j))
  let L := point b s
  have hL : 286 ≤ L := margin hr h _
  have hl : point b n ≤ L^(3+2*s)*t := by
    rw [pow_add,pow_mul]
    exact he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by rw [pow_two]; exact Nat.mul_le_mul_right _ hL) _)))
  have hh : (L^(3+2*s))^(n+1) ≤ point b n := by
    rw [← pow_mul]
    have ha : (3+2*s)*(n+1) ≤ 2^(n-s) := by
      apply le_trans _ (slack (n-s) (by omega))
      have h₁ : 3+2*s ≤ 10*(n-s+1) := by omega
      have h₂ : n+1 ≤ 5*(n-s+1) := by omega
      exact (Nat.mul_le_mul h₁ h₂).trans (by ring_nf; exact le_rfl)
    have hg := grow_gap hr h s (n-s)
    rw [Nat.add_sub_of_le (by omega : s ≤ n)] at hg
    exact (Nat.pow_le_pow_right (by omega : 0 < L) ha).trans hg
  have hy := margin hr h n
  have hb : point b n^n ≤ t^(n+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < point b n by omega)
    rw [← pow_succ']
    exact (Nat.pow_le_pow_left hl _).trans (by rw [mul_pow]; exact Nat.mul_le_mul_right _ hh)
  have ht' : 1 < t := by
    by_contra! ht'
    rw [show t = 1 by omega,one_pow] at hb
    have := le_self_pow₀ (show 1 ≤ point b n by omega) (by omega : n ≠ 0)
    omega
  refine ⟨j.val,(hi j).trans hs,t,ht',?_,hc,hp,hv,hb⟩
  intro p hpp hd
  have h₁ : p ∉ S := fun hh => ho p hh hd
  exact ⟨lt_of_not_ge (fun h => h₁ (Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h),hpp⟩))),
    fun h => h₁ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ h,hpp⟩))⟩

/-- A growing set of distinct primes dividing differences at one
endpoint but absent from all the denominators. -/
theorem test_many_primes (hr : r < 5) {z : ℝ} (hz : Test (cycle r) z) (n : ℕ) (hn : 512 ≤ n) :
    let b := witness (cycle r) z
    ∃ S : Finset ℕ, S.card = n/4+1 ∧ ∀ p ∈ S, Nat.Prime p ∧ n < p ∧
      (∀ l, ¬p ∣ b l) ∧ ∃ i ≤ n/2+2+n/4, p ∣ point b n - point b i := by
  let b := witness (cycle r) z
  let ok (p : ℕ) := p.Prime ∧ n < p ∧ (∀ l, ¬p ∣ b l) ∧
    ∃ i ≤ n/2+2+n/4, p ∣ point b n - point b i
  suffices hh : ∀ k ≤ n/4+1, ∃ S : Finset ℕ, S.card = k ∧ ∀ p ∈ S, ok p from hh _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨∅,by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨D,hD,ho⟩ := ih (by omega)
    obtain ⟨i,hi,T,ht,hp,_,hu,hd,_⟩ := wide_factor hr (test_data (properties _ hr).1 hz).chain n hn D (by omega)
    obtain ⟨p,hp',hv⟩ := Nat.exists_prime_and_dvd (show T ≠ 1 by omega)
    obtain ⟨hl,he⟩ := hp p hp' hv
    refine ⟨insert p D,by rw [Finset.card_insert_of_notMem he,hD],?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hh
    · exact ⟨hp',hl,fun l => hp'.coprime_iff_not_dvd.mp ((hu l).of_dvd_left hv),i,hi,hv.trans hd⟩
    exact ho q hh

end OddGreedy.PowerTest.Returns


/- # Coupling the square divisor, local expansion and large outside factors -/

namespace OddGreedy.PowerTest.Returns
open Box42 OddGreedy.PowerTest.Dyadic
set_option maxHeartbeats 1200000
variable {b : ℕ → ℕ} {r i j : ℕ}

lemma gain_data (hr : r < 5) :
    2 ≤ gain r ∧ gain r ∣ boundary r ∧ gain r ∣ modulus r ^ 6 := by
  interval_cases r <;> decide +kernel

lemma together (hr : r < 5) (h : Chain (cycle r) b) (hij : i < j)
    (k : ℕ) (hm : ∀ u < k, matchBlock (base r) b (i+u) (j+u)) {T : ℕ}
    (hc : T.Coprime (modulus r)) (hu : T.Coprime (point b i))
    (hd : T ∣ point b j - point b i) :
    point b i + T * (point b i ^ 2 * gain r ^ k) ≤ point b j := by
  have hp : gain r ^ k ∣ point b j - point b i := by
    cases k with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ k =>
      rw [pow_succ']
      exact (Nat.mul_dvd_mul_right (gain_data hr).2.1 _).trans ((prefix_iff hr h hij k).mp hm)
  have cop (x : ℕ) (hx : x.Coprime (modulus r)) : x.Coprime (gain r ^ k) :=
    ((hx.pow_right 6).of_dvd_right (gain_data hr).2.2).pow_right _
  have hs := ((cop _ (unit hr h (8*i))).pow_left 2).mul_dvd_of_dvd_of_dvd (square_dvd hr h hij) hp
  have ht := ((hu.pow_right 2).mul_right (cop _ hc)).mul_dvd_of_dvd_of_dvd hd hs
  have hl := increasing hr h hij
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt (increasing hr h hij)) ht
  omega

theorem test_joint (hr : r < 5) {t : ℝ} (ht : Test (cycle r) t)
    (n : ℕ) (hn : 512 ≤ n) (D : Finset ℕ) (hD : D.card ≤ n/4) :
    let b := witness (cycle r) t
    ∃ i ≤ n/2+2+n/4, ∃ T : ℕ, 1 < T ∧ (∀ p : ℕ, p.Prime → p ∣ T → n < p ∧ p ∉ D) ∧
      T.Coprime (modulus r) ∧ (∀ l, T.Coprime (b l)) ∧
      T ∣ point b n - point b i ∧ point b n^n ≤ T^(n+1) ∧
      ∃ k, (∀ u < k, matchBlock (base r) b (i+u) (n+u)) ∧ ¬matchBlock (base r) b (i+k) (n+k) ∧
        ¬boundary r * gain r^k ∣ point b n - point b i ∧
        point b i + T * (point b i ^ 2 * gain r^k) ≤ point b n := by
  classical
  let b := witness (cycle r) t
  have h : Chain (cycle r) b := (test_data (properties r hr).1 ht).chain
  obtain ⟨i,hi,T,hT,hp,hc,hu,hd,hg⟩ := wide_factor hr h n hn D hD
  have hij : i < n := by omega
  refine ⟨i,hi,T,hT,hp,hc,hu,hd,hg,?_⟩
  have hex : ∃ k, ¬ matchBlock (base r) b (i+k) (n+k) := by
    by_contra! hall
    let m := point b n
    have hl := together hr h hij m (fun u _ => hall u) hc (hu _) hd
    have hf := (Nat.lt_two_pow_self (n := m)).trans_le (Nat.pow_le_pow_left (gain_data hr).1 _)
    have h₁ := Nat.le_mul_of_pos_left (gain r^m) (pow_pos (show 0 < point b i from (h.adm _).2.1.pos) 2)
    have h₂ := Nat.le_mul_of_pos_left (point b i^2*gain r^m) (show 0 < T by omega)
    omega
  have hm (u) (hu : u < Nat.find hex) := not_not.mp (Nat.find_min hex hu)
  refine ⟨_,hm,Nat.find_spec hex,?_,together hr h hij _ hm hc (hu _) hd⟩
  exact fun hv => Nat.find_spec hex ((prefix_iff hr h hij _).mpr hv _ (by omega))

end OddGreedy.PowerTest.Returns


/-
# Denominator bounds and the arithmetic of the returns

Here the normalizing factor in the value bound can be a given integer
or the divisor T from the outside-prime argument.
-/

namespace OddGreedy.PowerTest.Windows
open Polynomial Box42 Returns OddGreedy.PowerTest.Dyadic
noncomputable section
set_option maxHeartbeats 1400000

variable {a : ℕ → ℕ} {t x : ℝ}

/-- The same exponent applies to every denominator in the indicated
range, for every power in the test. -/
theorem denominator_band (ha : Word a) (hp : EventuallyPeriodic a) (C L : ℕ) :
    ∃ E : ℕ, ∀ t, Test a t → ∀ n : ℕ, ∀ (p : ℤ) (q : ℕ),
      0 < q → (q:ℝ) ≤ (t^(2^n))^C → t^(2^n) ≤ (q:ℝ)^L →
      1 < |t^(2^n)-(p:ℝ)/q| * (q:ℝ)^E := by
  obtain ⟨D,hD⟩ := test_dyadic_measure ha hp C
  refine ⟨L*D,fun t ht n p q hq hl hu => ?_⟩
  rw [pow_mul]
  exact (hD t ht n p q hq hl).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (pow_nonneg (test_data ha ht).pos _) hu _) (abs_nonneg _))

def ValueBound (C d E : ℕ) (q x : ℝ) :=
  ∀ P : ℤ[X], P ≠ 0 → P.natDegree ≤ d → heightAtMost P (q^C) →
    1 < |aeval x P| * q^E

theorem polynomial_band (ha : Word a) (hp : EventuallyPeriodic a) (C d L : ℕ) :
    ∃ E, ∀ t, Test a t → ∀ n : ℕ, ∀ q : ℕ, (q:ℝ) ≤ t^(2^n) → t^(2^n) ≤ (q:ℝ)^L →
      ValueBound C d E q (t^(2^n)) := by
  obtain ⟨D,hD⟩ := polynomial_measure ha hp C d
  refine ⟨L*D,fun t ht n q hl hu P hP hd hh => ?_⟩
  rw [pow_mul]
  exact (hD t ht n P hP hd (fun j => (hh j).trans (pow_le_pow_left₀ (by positivity) hl _))).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (test_data ha ht).pos _) hu _)
      (abs_nonneg _))

lemma bracket (ht : 2 ≤ t) {q : ℕ} (hq : t ≤ q) :
    ∃ n : ℕ, (q:ℝ) ≤ t^(2^n) ∧ t^(2^n) ≤ (q:ℝ)^2 := by
  have he : ∃ n : ℕ, (q:ℝ) ≤ t^(2^n) := by
    refine ⟨q,?_⟩
    have hh := Nat.lt_two_pow_self (n := q)
    exact (show (q:ℝ) ≤ 2^q by exact_mod_cast hh.le).trans
      ((pow_le_pow_left₀ (by norm_num) ht _).trans (pow_le_pow_right₀ (by linarith) hh.le))
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  cases h : Nat.find he with
  | zero =>
    simp only [pow_zero,pow_one]
    exact hq.trans (le_self_pow₀ (by linarith) (by decide))
  | succ m =>
    have hh := lt_of_not_ge (Nat.find_min he (show m < Nat.find he by omega))
    rw [pow_succ (2:ℕ) m,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) hh.le _

/-- For every large q one dyadic scale between q and q² works for
all polynomials simultaneously. The scale is allowed to depend on q. -/
theorem at_every_height (ha : Word a) (hp : EventuallyPeriodic a) (C d : ℕ) :
    ∃ E, ∀ t, Test a t → ∀ q : ℕ, t ≤ q →
      ∃ n : ℕ, (q:ℝ) ≤ t^(2^n) ∧ t^(2^n) ≤ (q:ℝ)^2 ∧ ValueBound C d E q (t^(2^n)) := by
  obtain ⟨E,hE⟩ := polynomial_band ha hp C d 2
  refine ⟨E,fun t ht q hq => ?_⟩
  have h₂ : 2 ≤ t := by simpa using (size (test_data ha ht) 0).2.1
  obtain ⟨n,hl,hu⟩ := bracket h₂ hq
  exact ⟨n,hl,hu,hE t ht n q hl hu⟩

lemma comparable {X T n : ℕ} (ht : 1 < T) (hn : 512 ≤ n) (hb : X^n ≤ T^(n+1)) :
    X ≤ T^2 := by
  have he : X^n ≤ (T^2)^n := by
    rw [← pow_mul]
    exact hb.trans (Nat.pow_le_pow_right (by omega) (by omega))
  by_contra! bad
  exact (pow_lt_pow_left₀ bad (by omega) (by omega : n ≠ 0)).not_ge he

/-- The same T that divides an actual return difference gives the
height and the denominator of the power saving for polynomial values. -/
theorem joint_measure {r : ℕ} (hr : r < 5) (C d : ℕ) :
    ∃ E, ∀ t, Test (cycle r) t → ∀ n : ℕ, 512 ≤ n → ∀ D : Finset ℕ, D.card ≤ n/4 →
      let b := witness (cycle r) t
      ∃ i ≤ n/2+2+n/4, ∃ T : ℕ, 1 < T ∧ (∀ p : ℕ, p.Prime → p ∣ T → n < p ∧ p ∉ D) ∧
        T.Coprime (modulus r) ∧ (∀ l, T.Coprime (b l)) ∧
        T ∣ point b n - point b i ∧ point b n^n ≤ T^(n+1) ∧
        ValueBound C d E T (t^(2^(8*n))) ∧
        ∃ k, (∀ u < k, matchBlock (base r) b (i+u) (n+u)) ∧ ¬matchBlock (base r) b (i+k) (n+k) ∧
          ¬boundary r * gain r^k ∣ point b n - point b i ∧
          point b i + T * (point b i ^ 2 * gain r^k) ≤ point b n := by
  have ha := (properties r hr).1
  obtain ⟨E,hE⟩ := polynomial_band ha (periodic_cycle r) C d (2*3)
  refine ⟨E,fun t ht n hn D hD => ?_⟩
  obtain ⟨i,hi,T,hT,hp,hc,hu,hd,hb,hk⟩ := test_joint hr ht n hn D hD
  refine ⟨i,hi,T,hT,hp,hc,hu,hd,hb,hE t ht _ _ ?_ ?_,hk⟩
  · have hh := increasing hr (test_data ha ht).chain (show i < n by omega)
    have hl := (Nat.le_of_dvd (Nat.sub_pos_of_lt hh) hd).trans (Nat.sub_le _ _)
    exact le_trans (by exact_mod_cast hl) ((test_data ha ht).upper _)
  rw [pow_mul (T:ℝ) 2]
  have hl : (witness (cycle r) t (8*n):ℝ) ≤ (T:ℝ)^2 := by exact_mod_cast comparable hT hn hb
  exact (size (test_data ha ht) (8*n)).2.2.2.trans
    (pow_le_pow_left₀ (by positivity) hl _)

end
end OddGreedy.PowerTest.Windows

