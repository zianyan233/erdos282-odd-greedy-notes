import UpstreamSource

/-!
# A numerator-only bound for the number of exceptional labels

At each step, each price is rounded down separately before summing.
The slack in this integer bound controls the deviation of log₃ of the
numerators from the rotation by log₃ 2, as well as the pure-label count.
-/

open Filter Finset
namespace OddGreedy.Source

variable {a b d g : ℕ → ℕ} {n p i Y : ℕ}

/-- The canonical set of exceptional indices for the prime cutoff Y. -/
def marked (d g : ℕ → ℕ) (n Y : ℕ) : Finset ℕ :=
  (Y.primesLE ∪ (cost g n).primeFactors).biUnion (occurrences d n)

def pure (d g : ℕ → ℕ) (n Y : ℕ) := range n \ marked d g n Y

theorem Prefix.marked_outside (h : Prefix a b d g n) :
    Outside b d g n Y (marked d g n Y) := by
  constructor
  · intro j hj
    obtain ⟨_,_,hm⟩ := mem_biUnion.mp hj
    exact (mem_filter.mp hm).1
  intro j hj hn
  have hh (p) (hp : p ∈ (d j).primeFactors) :
      p ∉ Y.primesLE ∪ (cost g n).primeFactors := by
    exact fun ht => hn (mem_biUnion.mpr ⟨p,ht,mem_filter.mpr ⟨mem_range.mpr hj,hp⟩⟩)
  have hu := h.whole_label hj fun p hp ht => hh p hp (mem_union_right _ ht)
  refine ⟨hu.1,fun p hp => ⟨?_,hu.2 p hp⟩⟩
  by_contra! hm
  exact hh p hp (mem_union_left _ (Nat.mem_primesLE.mpr ⟨hm,(Nat.mem_primeFactors.mp hp).1⟩))

theorem Prefix.rounded_hits (h : Prefix a b d g n) (odd : ∀ j<n, Odd (d j)) (hy : 8≤Y)
    (hp : p ∈ Y.primesLE ∪ (cost g n).primeFactors) :
    (occurrences d n p).card ≤ (if p ∈ Y.primesLE then 1 else 0)
      + Nat.log 3 p * (cost g n).factorization p := by
  by_cases hne : (occurrences d n p).Nonempty
  · obtain ⟨j,hj⟩ := hne
    obtain ⟨ht,hd⟩ := mem_filter.mp hj
    obtain ⟨hq,hdiv,_⟩ := Nat.mem_primeFactors.mp hd
    have h3 : 3 ≤ p := by
      have h2 := hq.two_le
      have hv := Nat.odd_iff.mp (odd j (mem_range.mp ht))
      have hnot : p ≠ 2 := by
        rintro rfl
        have := Nat.mod_eq_zero_of_dvd hdiv
        omega
      omega
    have hh := h.multiplicity hq
    split
    · have hl : 1 ≤ Nat.log 3 p := Nat.le_log_of_pow_le (by decide) (by simpa using h3)
      have := Nat.mul_le_mul_right ((cost g n).factorization p) hl
      omega
    · rename_i hn
      have h9 : 9 ≤ p := by
        by_contra! hx
        exact hn (Nat.mem_primesLE.mpr ⟨by omega,hq⟩)
      have hl : 2 ≤ Nat.log 3 p := Nat.le_log_of_pow_le (by decide) h9
      have hv := (hq.dvd_iff_one_le_factorization h.cost_pos.ne').mp
        (Nat.dvd_of_mem_primeFactors ((mem_union.mp hp).resolve_left hn))
      have := Nat.mul_le_mul_right ((cost g n).factorization p) hl
      omega
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

theorem round_prime_logs (T : Finset ℕ) {c : ℕ} (hc : 0<c) :
    ∑ p ∈ T, Nat.log 3 p * c.factorization p ≤ Nat.log 3 c := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [← Finset.prod_pow_eq_pow_sum]
  refine le_trans ?_ (part_le T hc.ne')
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p _
  by_cases hp : p = 0
  · subst p; simp
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ hp) _

theorem Prefix.marked_bound (h : Prefix a b d g n) (odd : ∀ j<n, Odd (d j)) (hy : 8≤Y) :
    (marked d g n Y).card ≤ Y.primeCounting + ∑ i ∈ range n, Nat.log 3 (g i) := by
  let T := Y.primesLE ∪ (cost g n).primeFactors
  calc
    _ ≤ ∑ p ∈ T, (occurrences d n p).card := card_biUnion_le
    _ ≤ ∑ p ∈ T, ((if p ∈ Y.primesLE then 1 else 0)
          + Nat.log 3 p * (cost g n).factorization p) := sum_le_sum fun _ hp => h.rounded_hits odd hy hp
    _ = Y.primeCounting + ∑ i ∈ range n, ∑ p ∈ T, Nat.log 3 p * (g i).factorization p := by
      rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr (show Y.primesLE ⊆ T from subset_union_left),
          sum_const, smul_eq_mul, mul_one, Nat.primesLE_card_eq_primeCounting]
      congr 1
      rw [sum_comm (s := range n)]
      apply sum_congr rfl
      intro p _
      rw [cost, Nat.factorization_prod_apply (fun i hi => (h.gpos i (mem_range.mp hi)).ne'),
          Finset.mul_sum]
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum fun i hi => round_prime_logs T
      (h.gpos i (mem_range.mp hi))) _

def capacity (x y : ℕ) := Nat.log 3 ((2*x-1)/y)

theorem Prefix.local_price (h : Prefix a b d g n) (hi : i<n) :
    Nat.log 3 (g i) ≤ capacity (a i) (a (i+1)) ∧
    3^capacity (a i) (a (i+1)) * a (i+1) < 2*a i := by
  have he := h.gap i hi
  have hp := h.apos (i+1) hi
  have hl := (Nat.le_div_iff_mul_le hp).mpr (show g i*a (i+1) ≤ 2*a i-1 by omega)
  have hn := (h.gpos i hi).trans_le hl
  exact ⟨Nat.log_mono_right hl, (Nat.le_div_iff_mul_le hp).mp
    (Nat.pow_log_le_self 3 hn.ne') |>.trans_lt (by have := h.apos i hi.le; omega)⟩

theorem Prefix.cap_count (h : Prefix a b d g n) (odd : ∀ j<n, Odd (d j)) (hy : 8≤Y) :
    n ≤ (pure d g n Y).card + Y.primeCounting +
      ∑ i ∈ range n, capacity (a i) (a (i+1)) := by
  have hm := (h.marked_bound odd hy).trans (Nat.add_le_add_left
    (sum_le_sum fun i hi => (h.local_price (mem_range.mp hi)).1) _)
  have hs := le_card_sdiff (marked d g n Y) (range n)
  rw [card_range] at hs
  unfold pure
  omega

noncomputable def rot := Real.logb 3 2
noncomputable def ht (u : ℕ) := Real.logb 3 (u:ℝ)
noncomputable def slack (x y m : ℕ) : ℝ := ht x + rot - ht y - m
noncomputable def drift (a : ℕ → ℕ) (i : ℕ) :=
  slack (a i) (a (i+1)) (capacity (a i) (a (i+1)))

theorem slack_pos {x y m : ℕ} (hy : 0<y) (he : 3^m*y < 2*x) : 0 < slack x y m := by
  have hx : 0 < x := by omega
  have he' : (3:ℝ)^m*y < 2*x := by exact_mod_cast he
  have h := Real.logb_lt_logb (by norm_num : (1:ℝ)<3) (by positivity) he'
  have hid : Real.logb 3 3 = 1 := by
    unfold Real.logb
    exact div_self (Real.log_pos (by norm_num : (1:ℝ)<3)).ne'
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, hid] at h
  unfold slack ht rot
  linarith

theorem Prefix.drift_pos (h : Prefix a b d g n) (hi : i<n) : 0 < drift a i :=
  slack_pos (h.apos _ hi) (h.local_price hi).2

theorem total_slack (a m : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ range n, slack (a j) (a (j+1)) (m j) =
      ht (a 0) - ht (a n) + rot*n - ∑ j ∈ range n, (m j:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, Nat.cast_succ]
    unfold slack
    ring

noncomputable def excess (a d g : ℕ → ℕ) (n Y : ℕ) : ℝ :=
  ((pure d g n Y).card:ℝ) + Y.primeCounting - (1-rot)*n + ht (a 0) - ht (a n)

theorem Prefix.slack_bound (h : Prefix a b d g n) (odd : ∀ j<n, Odd (d j)) (hy : 8≤Y) :
    ∑ i ∈ range n, slack (a i) (a (i+1)) (Nat.log 3 (g i)) ≤ excess a d g n Y := by
  have hs := le_card_sdiff (marked d g n Y) (range n)
  rw [card_range] at hs
  have hm := h.marked_bound odd hy
  have hc : n ≤ (pure d g n Y).card + Y.primeCounting + ∑ i ∈ range n, Nat.log 3 (g i) := by
    unfold pure
    omega
  have hc' : (n:ℝ) ≤ (pure d g n Y).card + (Y.primeCounting:ℝ) +
      ∑ i ∈ range n, (Nat.log 3 (g i) : ℝ) := by exact_mod_cast hc
  rw [total_slack]
  unfold excess
  linarith

theorem Prefix.drift_bound (h : Prefix a b d g n) (odd : ∀ j<n, Odd (d j)) (hy : 8≤Y) :
    ∑ i ∈ range n, drift a i ≤ excess a d g n Y := by
  apply le_trans _ (h.slack_bound odd hy)
  apply sum_le_sum
  intro i hi
  unfold drift slack
  exact sub_le_sub_left (by exact_mod_cast (h.local_price (mem_range.mp hi)).1) _

noncomputable def phase (k : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2*Real.pi*k*t:ℝ):ℂ))

theorem phase_add (k : ℕ) (s t : ℝ) : phase k (s+t) = phase k s * phase k t := by
  unfold phase
  rw [mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]

@[simp] theorem phase_norm (k : ℕ) (s : ℝ) : ‖phase k s‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem phase_integer (k n : ℕ) : phase k n = 1 := by
  unfold phase
  rw [show Complex.I * ((2*Real.pi*k*n:ℝ):ℂ) =
    ((k*n:ℕ):ℂ) * (2*(Real.pi:ℂ)*Complex.I) by push_cast; ring,
    Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]

theorem phase_gap (k : ℕ) {t : ℝ} (ht : 0≤t) : ‖phase k t-1‖ ≤ 2*Real.pi*k*t := by
  unfold phase
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    (le_of_eq ((Real.norm_eq_abs _).trans (abs_of_nonneg (by positivity))))

theorem phase_step (k : ℕ) (x y m : ℕ) (hs : 0 ≤ slack x y m) :
    ‖phase k rot*phase k (ht x) - phase k (ht y)‖ ≤ 2*Real.pi*k*slack x y m := by
  rw [← phase_add, show rot+ht x = ht y+slack x y m+(m:ℝ) by unfold slack; ring,
    phase_add,phase_integer, mul_one, phase_add, ← mul_sub_one, norm_mul, phase_norm, one_mul]
  exact phase_gap k hs

/-- The deviation of every Weyl sum of the numerators from zero
is charged to the excess number of pure labels. -/
theorem Prefix.weyl_bound (h : Prefix a b d g n) (odd : ∀ j<n, Odd (d j)) (hy : 8≤Y) (k : ℕ) :
    ‖phase k rot - 1‖ * ‖∑ i ∈ range n, phase k (ht (a i))‖ ≤
      2 + 2*Real.pi*k*excess a d g n Y := by
  let u := fun i => phase k (ht (a i))
  have htel := sum_range_sub u n
  have he : (phase k rot - 1)*(∑ i ∈ range n, u i) =
      (∑ i ∈ range n, (phase k rot*u i - u (i+1))) + (u n-u 0) := by
    rw [← htel, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  rw [← norm_mul,he]
  refine (norm_add_le _ _).trans ?_
  rw [add_comm]
  refine add_le_add (by simpa only [u,phase_norm,one_add_one_eq_two] using norm_sub_le (u n) (u 0)) ?_
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.drift_bound odd hy) (by positivity : 0≤2*Real.pi*k))
  rw [mul_sum]
  exact sum_le_sum fun i hi => phase_step k _ _ _ (h.drift_pos (mem_range.mp hi)).le


theorem phase_ne_one {k : ℕ} (hk : 0 < k) : phase k rot ≠ 1 := by
  intro he
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp he
  have hprod : ((k:ℝ)*rot:ℝ) = m := by
    have h₁ : (2*Real.pi*k*rot : ℝ) = (m:ℝ)*(2*Real.pi) := by
      have := congrArg Complex.im hm
      simpa using this
    apply mul_left_cancel₀ (by positivity : (2*Real.pi:ℝ) ≠ 0)
    linarith
  have hpos : 0 < rot := Real.logb_pos (by norm_num) (by norm_num)
  have h₀ : 0 < m := by
    have : (0:ℝ) < m := by rw [← hprod]; positivity
    exact_mod_cast this
  have hh : Real.logb 3 ((2:ℝ)^k) = (m.toNat:ℝ) := by
    rw [Real.logb_pow,show (m.toNat:ℝ) = (m:ℝ) by exact_mod_cast Int.toNat_of_nonneg h₀.le]
    exact hprod
  have heq := (Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) (by positivity)).mp hh
  rw [Real.rpow_natCast] at heq
  have heq' : 3^m.toNat = (2:ℕ)^k := by exact_mod_cast heq
  have hd := dvd_pow_self (2:ℕ) hk.ne'
  rw [← heq'] at hd
  exact (by decide : ¬2 ∣ (3:ℕ)) ((show Nat.Prime 2 by decide).dvd_of_dvd_pow hd)


open scoped Topology

private theorem primes_ratio : Tendsto (fun n : ℕ => (n.primeCounting:ℝ)/n) atTop (𝓝 0) := by
  have tn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht := Real.tendsto_log_atTop.comp tn
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity)
    ?_ (tendsto_const_nhds.div_atTop ht (a := Real.log 4+1))
  filter_upwards [tn.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1)),
    eventually_ge_atTop 2] with n hpi hn
  rw [Nat.floor_natCast] at hpi
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  change (n.primeCounting:ℝ) / n ≤ (Real.log 4 + 1) / Real.log (n:ℝ)
  rw [div_le_div_iff₀ (by linarith) (Real.log_pos hn')]
  exact (le_div_iff₀ (Real.log_pos hn')).mp hpi

/-- A subsequence attaining the original lower bound obeys Weyl's
criterion for base-three log heights along the same horizons. -/
theorem saturation_weyl {s : ℕ → ℕ} (pref : ∀ n, Prefix a b d g n) (odd : ∀ j, Odd (d j))
    (hs : Tendsto s atTop atTop)
    (hp : Tendsto (fun j => ((pure d g (s j) (s j)).card:ℝ) / s j) atTop (𝓝 (1-rot)))
    (k : ℕ) (hk : 0<k) :
    Tendsto (fun j => (∑ i ∈ range (s j), phase k (ht (a i))) / (s j:ℂ)) atTop (𝓝 0) := by
  have tn : Tendsto (fun j => (s j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs
  have hπ : Tendsto (fun j => ((s j).primeCounting:ℝ)/(s j)) atTop (𝓝 0) := primes_ratio.comp hs
  have ch : 0 < ‖phase k rot - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (phase_ne_one hk))
  let T (j : ℕ) : ℝ := ((pure d g (s j) (s j)).card:ℝ)/s j +
    ((s j).primeCounting:ℝ)/s j - (1-rot) + ht (a 0)/s j
  have hT : Tendsto T atTop (𝓝 0) := by
    simpa only [add_zero,sub_self] using
      (((hp.add hπ).sub_const (1-rot)).add
        ((tendsto_const_nhds (x := ht (a 0))).div_atTop tn))
  have hb : Tendsto (fun j => (2/(s j:ℝ)+2*Real.pi*k*T j)/‖phase k rot-1‖) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (2:ℝ))).div_atTop tn).add
      (hT.const_mul (2*Real.pi*k))).div_const ‖phase k rot-1‖
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ hb
  filter_upwards [hs.eventually (eventually_ge_atTop 8)] with j hj
  have hn : 0 < (s j:ℝ) := by exact_mod_cast (show 0<s j by omega)
  have hu := (pref (s j)).weyl_bound (fun i _ => odd i) hj k
  have h₀ : 0 ≤ ht (a (s j)) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (pref (s j)).apos _ le_rfl)
  have h₁ : excess a d g (s j) (s j) ≤ T j*s j := by
    unfold excess T
    rw [add_mul,sub_mul,sub_mul,add_mul,div_mul_cancel₀ _ hn.ne',div_mul_cancel₀ _ hn.ne',
      div_mul_cancel₀ _ hn.ne']
    linarith
  have h₂ := hu.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h₁ (by positivity)))
  rw [norm_div,Complex.norm_natCast,le_div_iff₀ ch,div_mul_eq_mul_div,div_le_iff₀ hn,
      add_mul,div_mul_cancel₀ _ hn.ne']
  linarith


private lemma cost_drop (x y m : ℕ) (hy : 2 ≤ y) (hpar : (x+y)%2=1)
    (h : 3^m*y<2*x) : 6*m+y ≤ x+3+(y-(x+3)) := by
  have hp (k : ℕ) (hk : 0<k) : 6*k ≤ 3^k + 3 := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k=0
      · subst k; decide
      have := ih (by omega)
      have := Nat.pow_le_pow_right (by decide : 0<3) (show 1 ≤ k by omega)
      rw [pow_succ]
      omega
  by_cases hm : m=0
  · omega
  have hl := Nat.mul_le_mul_left (3^m-2) hy
  rw [Nat.sub_mul,Nat.sub_mul] at hl
  have hp' := hp m (by omega)
  have hlt : 3^m-2 < x-y := by omega
  omega

/-- The excess rise over three pays for any loss relative to half purity. -/
theorem Prefix.variation_count (h : Prefix a b d g n) (odd : ∀ j<n, Odd (d j))
    (ha : ∀ j ≤ n, 2 ≤ a j) (par : ∀ j<n, (a j+a (j+1))%2=1) (hy : 8≤Y) :
    3*n+a n ≤ 6*((pure d g n Y).card+Y.primeCounting)+a 0+
      ∑ j ∈ range n, (a (j+1)-(a j+3)) := by
  have hp := h.cap_count odd hy
  have hsum : (∑ j ∈ range n, (6*capacity (a j) (a (j+1))+a (j+1))) ≤
      ∑ j ∈ range n, (a j+3+(a (j+1)-(a j+3))) := by
    exact sum_le_sum fun j hj => cost_drop _ _ _ (ha _ (mem_range.mp hj))
      (par _ (mem_range.mp hj)) (h.local_price (mem_range.mp hj)).2
  have ht : (∑ j ∈ range n, a (j+1))+a 0 = (∑ j ∈ range n, a j)+a n :=
    (sum_range_succ' a n).symm.trans (sum_range_succ a n)
  rw [sum_add_distrib,sum_add_distrib, sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum] at hsum
  omega

open Erdos282
open OddGreedy.Forced

/-- The finite numerator bound and Weyl criterion hold on the choices
of any counterexample to the upstream termination statement. -/
theorem upstream_rotation {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    (h : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0)) :
    ∃ d g : ℕ → ℕ, (∀ n, Prefix (A x) (B x) d g n) ∧
      (∀ n, Outside (B x) d g n n (marked d g n n)) ∧
      (∀ n, 8≤n →
        (∑ i ∈ range n, drift (A x) i ≤ excess (A x) d g n n) ∧
        3*n+A x n ≤ 6*((pure d g n n).card+n.primeCounting)+A x 0+
          ∑ j ∈ range n, (A x (j+1)-(A x j+3))) ∧
      (∀ s : ℕ → ℕ, Tendsto s atTop atTop →
        Tendsto (fun j => ((pure d g (s j) (s j)).card:ℝ)/s j) atTop (𝓝 (1-rot)) →
        ∀ k : ℕ, 0<k → Tendsto (fun j =>
          (∑ i ∈ range (s j), phase k (ht (A x i))) / (s j:ℂ)) atTop (𝓝 0)) := by
  obtain ⟨d,g,_,ho,hp⟩ := prefixes hx hx_den h
  refine ⟨d,g,hp,fun n => (hp n).marked_outside,?_,
    fun _ hs he => saturation_weyl hp ho hs he⟩
  intro n hn
  refine ⟨(hp n).drift_bound (fun i _ => ho i) hn,
    (hp n).variation_count (fun i _ => ho i)
      (fun i _ => two_inf hx hx_den h (show 6 ≤ 8+i by omega)) ?_ hn⟩
  intro i _
  obtain ⟨w,f,st⟩ := (tail_info (ready_inf hx hx_den h (show 6 ≤ 8+i by omega))).2.2
  have he := congrArg (fun z => z%2) st.eq
  simp only [Nat.mul_mod,Nat.add_mod,Nat.mod_mod,Nat.odd_iff.mp st.on',
    Nat.odd_iff.mp st.odd.1, Nat.odd_iff.mp st.ob,one_mul,mul_one] at he
  change (U x (8+i)+U x (8+i+1))%2=1
  omega

end OddGreedy.Source

#print axioms OddGreedy.Source.Prefix.marked_outside
#print axioms OddGreedy.Source.Prefix.marked_bound
#print axioms OddGreedy.Source.Prefix.cap_count
#print axioms OddGreedy.Source.Prefix.drift_bound
#print axioms OddGreedy.Source.Prefix.weyl_bound
#print axioms OddGreedy.Source.phase_ne_one
#print axioms OddGreedy.Source.saturation_weyl
#print axioms OddGreedy.Source.Prefix.variation_count
#print axioms OddGreedy.Source.upstream_rotation
