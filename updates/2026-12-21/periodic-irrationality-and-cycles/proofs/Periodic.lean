import AlgebraicWindows

/-!
# Uniform bounds for all dyadic powers on eventually periodic words

Starts with bounded symbol have a uniform exponent, even across
different words. The original scales through the prefix are retained.
-/

namespace OddGreedy.PowerTest.Windows
open Filter Hyperreal Moving Wide
noncomputable section
set_option maxHeartbeats 1600000

variable {a b v : ℕ → ℕ} {t : ℝ}

lemma suffix (h : Data a b t) (i : ℕ) (hv : tail a i = v) :
    Word v ∧ Chain v (tail b i) := by
  subst v
  refine ⟨⟨fun k => h.word.pos _,fun k => h.word.gap _⟩,fun k => ⟨?_,(h.chain.adm _).2⟩,
    fun k => h.chain.law _⟩
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)) (h.chain.adm (i+k)).1
  have hc := Nat.mul_le_mul_left (2^k) (h.word.bound i)
  unfold cap tail at *
  rw [pow_add]
  simpa only [Nat.add_zero,mul_left_comm,mul_comm,mul_assoc] using hc

lemma aligned (h : Data a b t) (i : ℕ) (hv : tail a i = v) (k : ℕ) :
    v k * b (i+(k+1)) = b (i+k) * (b (i+k) + v (k+1)) := by
  subst v
  exact h.chain.law _

def shifted (a : ℕ → ℕ) (i k : ℕ) (y : ℝ) := y^(2^k)/scale a (i+k)

lemma squared (ha : Word a) (i : ℕ) (hv : tail a i = v) (k : ℕ) (y : ℝ) :
    shifted a i k y ^ 2 = 2 * (v k:ℝ) * shifted a i (k+1) y := by
  subst v
  have hx : (a (i+k):ℝ) ≠ 0 := by exact_mod_cast (ha.pos _).ne'
  have hs : (scale a (i+k):ℝ) ≠ 0 := by exact_mod_cast (ha.scale_pos _).ne'
  unfold shifted tail
  rw [← Nat.add_assoc,scale,pow_succ (2:ℕ) k,pow_mul]
  push_cast
  field_simp

lemma near (h : Data a b t) (i k N : ℕ) (hk : k ≤ N) {y : ℝ}
    (hy : |t^(2^i)-y| * (t^(2^i))^(2*2^N) ≤ 1) :
    |shifted a i k y - 2*(b (i+k):ℝ) - a (i+k+1)| ≤ 2 := by
  let x := t^(2^i)
  have hx : 2 ≤ x := (size h i).2.1
  have hl : |x-y| ≤ 1 :=
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by linarith : 1 ≤ x))).trans hy
  have hu : |x|+1 ≤ x^2 := by rw [abs_of_nonneg (by linarith : 0 ≤ x)]; nlinarith
  have hv : |y| ≤ x^2 := by
    have := abs_sub_abs_le_abs_sub y x
    rw [abs_sub_comm] at this
    linarith
  have hp : |x^(2^k)-y^(2^k)| ≤ 1 := by
    rw [pow_mul] at hy
    exact (RationalWindows.stability hu hv _).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by nlinarith : 1 ≤ x^2) (Nat.pow_le_pow_right (by decide) hk))
      (abs_nonneg _)).trans hy)
  have hd : 1 ≤ (scale a (i+k):ℝ) := by exact_mod_cast h.word.scale_pos _
  have hh : |shifted a i k y - wave a (i+k) t| ≤ 1 := by
    rw [shifted,wave,pow_add,pow_mul,← sub_div,abs_div,abs_sub_comm,
      abs_of_pos (by linarith : 0 < (scale a (i+k):ℝ))]
    exact (div_le_self (abs_nonneg _) hd).trans hp
  rw [sub_sub]
  refine (abs_sub_le _ (wave a (i+k) t) _).trans ?_
  rw [← sub_sub]
  linarith [h.center (i+k)]

lemma push_height (h : Data a b t) (i k C d : ℕ) {y : ℝ}
    (hy : Small d ((t^(2^i))^C) y) :
    Small d ((b (i+k):ℝ)^(3*(C+1))) (shifted a i k y) := by
  obtain ⟨_,_,hs,hb⟩ := size h (i+k)
  apply hy.push _ _ (h.word.scale_pos _)
  rw [← pow_mul,mul_comm C,pow_mul,← pow_mul t,← pow_add,pow_mul _ 3,pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ (pow_nonneg h.pos _) hb _) (hs.trans hb)
    (by positivity) (by positivity)

lemma finite_value (u : ℕ → ℕ) (L : ℕ) (h : ∀ᶠ n in U, u n ≤ L) :
    ∃ x, ∀ᶠ n in U, u n = x := by
  induction L with
  | zero =>
    refine ⟨0,?_⟩
    filter_upwards [h] with n hn
    omega
  | succ L ih =>
    have hh : ∀ᶠ n in U, u n ≤ L ∨ u n = L+1 := by
      filter_upwards [h] with n hn
      omega
    rcases Ultrafilter.eventually_or.mp hh with hv|hv
    · exact ih hv
    exact ⟨_,hv⟩

/-- Select a subsequence of windows agreeing on ever longer prefixes.
The bound only concerns the first symbol of each window. -/
lemma cluster (u : ℕ → ℕ → ℕ) (hu : ∀ n, Word (u n)) (K : ℕ) (hk : ∀ n, u n 0 ≤ K)
    (hp : ∀ n, Alternating (u n)) :
    ∃ v, Word v ∧ Alternating v ∧ ∃ I : ℕ → ℕ, ∀ n,
      n ≤ I n ∧ ∀ k ≤ 2*n+1, u (I n) k = v k := by
  choose v hv using fun k => finite_value (fun n => u n k) (2^k*K)
    (Eventually.of_forall fun n => ((hu n).bound k).trans (Nat.mul_le_mul_left _ (hk n)))
  have word : Word v := by
    constructor
    · intro k
      obtain ⟨n,hn⟩ := (hv k).exists
      rw [← hn]
      exact (hu n).pos _
    intro k
    obtain ⟨n,hn,hm⟩ := ((hv k).and (hv (k+1))).exists
    rw [← hn,← hm]
    exact (hu n).gap _
  have parity : Alternating v := by
    intro k
    obtain ⟨n,hn,hm⟩ := ((hv k).and (hv (k+1))).exists
    rw [← hn,← hm]
    exact hp _ _
  have agree (N : ℕ) : ∀ᶠ n in U, ∀ k ≤ N, u n k = v k := by
    induction N with
    | zero => simpa using hv 0
    | succ N ih =>
      filter_upwards [ih,hv (N+1)] with n hn he
      intro k hk
      rcases hk.eq_or_lt with rfl|hl
      · exact he
      exact hn _ (by omega)
  have hex (n : ℕ) : ∃ m : ℕ, n ≤ m ∧ ∀ k ≤ 2*n+1, u m k = v k := by
    have ht : ∀ᶠ m in U, n ≤ m := (eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop
    exact (ht.and (agree (2*n+1))).exists
  exact ⟨v,word,parity,fun n => (hex n).choose,fun n => (hex n).choose_spec⟩

/-- Even for varying, nonperiodic words a single exponent works at
every index whose symbol is bounded by K. -/
theorem bounded_symbol (K C d : ℕ) :
    ∃ D : ℕ, ∀ a, Word a → ∀ t, Test a t → ∀ i, a i ≤ K → ∀ y,
      Small d ((t^(2^i))^C) y → 1 < |t^(2^i)-y| * (t^(2^i))^D := by
  by_contra! bad
  choose a ha t ht i hi y hy he using fun n : ℕ => bad (2*2^(2*n))
  let b n := witness (a n) (t n)
  have h (n) : Data (a n) (b n) (t n) := test_data (ha n) (ht n)
  have hu (n) := suffix (h n) (i n) rfl
  obtain ⟨v,hv,hp,I,hI⟩ := cluster (fun n => tail (a n) (i n)) (fun n => (hu n).1) K hi
    (fun n => alternates (hu n).1 (hu n).2)
  let f s n := b (I n) (i (I n)+(n+s))
  let g s n := shifted (a (I n)) (i (I n)) (n+s) (y (I n))
  have htall (s n : ℕ) : (2:ℝ)^(2^(n+s)) ≤ f s n :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_left (n+s) (i (I n))))).trans (size (h (I n)) _).1
  have hF : Frame v (fun s => ofSeq fun n => (f s n:ℝ)) (fun s => ofSeq (g s)) := by
    refine ⟨hv,?_,?_,?_,?_,?_⟩
    · intro s
      apply (ofSeq_le_ofSeq (f := fun _ => 1)).mpr
      exact Eventually.of_forall fun n => (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (htall s n)
    · intro s hs
      apply (hs.tiny s).not_ge
      exact (ofSeq_le_ofSeq.mpr (Eventually.of_forall (htall s))).trans (le_abs_self _)
    · intro s
      have hoff : Slow (ofSeq (g s) - 2 * ofSeq (fun n => (f s n:ℝ)) - B v (s+1)) := by
        apply (show Slow 2 by simpa using slow_nat 2).down
        change |ofSeq (fun n => g s n - 2*(f s n:ℝ) - v (n+s+1))| ≤ 2
        rw [abs_seq]
        apply (ofSeq_le_ofSeq (g := fun _ => 2)).mpr
        apply Eventually.filter_mono Nat.hyperfilter_le_atTop
        filter_upwards [eventually_ge_atTop s] with n hn
        have := (hI n).1
        rw [← (hI n).2 (n+s+1) (by omega)]
        exact near (h (I n)) _ _ (2*I n) (by omega : n+s ≤ 2*I n) (he (I n))
      simpa only [sub_add_cancel] using hoff.add (letter_mem hv (s+1)).1
    · intro s
      change ofSeq (fun n => (v (n+s):ℝ)*f (s+1) n) =
        ofSeq (fun n => (f s n:ℝ)*(f s n+(v (n+s+1):ℝ)))
      apply eq_seq.mpr
      apply Eventually.filter_mono Nat.hyperfilter_le_atTop
      filter_upwards [eventually_ge_atTop s] with n hn
      rw [← (hI n).2 (n+s) (by omega),← (hI n).2 (n+s+1) (by omega)]
      unfold f
      exact_mod_cast aligned (h (I n)) (i (I n)) rfl (n+s)
    · intro s
      change ofSeq (fun n => g s n ^ 2) = ofSeq (fun n => 2*(v (n+s):ℝ)*g (s+1) n)
      apply eq_seq.mpr
      apply Eventually.filter_mono Nat.hyperfilter_le_atTop
      filter_upwards [eventually_ge_atTop s] with n hn
      rw [← (hI n).2 (n+s) (by omega)]
      exact squared (ha (I n)) (i (I n)) rfl (n+s) _
  exact incompatible hF hp d (3*(C+1)) (Nat.succ_le_of_lt (by positivity))
    htall (fun s n => push_height (h (I n)) _ _ _ _ (hy (I n)))

theorem common_tail (ha : Word a) (v : ℕ → ℕ) (C d : ℕ) :
    ∃ D : ℕ, ∀ t, Test a t → ∀ i, tail a i = v → ∀ y,
      Small d ((t^(2^i))^C) y → 1 < |t^(2^i)-y| * (t^(2^i))^D := by
  obtain ⟨D,hD⟩ := bounded_symbol (v 0) C d
  exact ⟨D,fun t ht i he => hD a ha t ht i (by rw [← he]; exact le_rfl)⟩

def EventuallyPeriodic (a : ℕ → ℕ) := ∃ s p : ℕ, 0 < p ∧ ∀ i ≥ s, a (i+p) = a i

lemma finite_tails (hp : EventuallyPeriodic a) :
    ∃ L, ∀ i, ∃ j < L, tail a i = tail a j := by
  obtain ⟨s,p,hp,per⟩ := hp
  refine ⟨s+p,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < s+p
    · exact ⟨i,hi,rfl⟩
    obtain ⟨j,hj,he⟩ := ih (i-p) (by omega)
    refine ⟨j,hj,Eq.trans ?_ he⟩
    funext k
    unfold tail
    simpa only [show i-p+k+p = i+k by omega] using per (i-p+k) (by omega)

/-- Uniform separation even from bounded-degree algebraic numbers,
simultaneously at all dyadic scales of every passing parameter. -/
theorem algebraic_measure (ha : Word a) (hp : EventuallyPeriodic a) (C d : ℕ) :
    ∃ D : ℕ, ∀ t, Test a t → ∀ n : ℕ, ∀ y, Small d ((t^(2^n))^C) y →
      1 < |t^(2^n)-y| * (t^(2^n))^D := by
  obtain ⟨L,hL⟩ := finite_tails hp
  choose D hD using fun j => common_tail ha (tail a j) C d
  refine ⟨(Finset.range L).sup D,?_⟩
  intro t ht n y hy
  obtain ⟨j,hj,he⟩ := hL n
  have hx := (size (test_data ha ht) n).2.1
  exact (hD _ t ht n he y hy).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (Finset.le_sup (f := D) (Finset.mem_range.mpr hj)))
    (abs_nonneg _))

def Bound (C D : ℕ) (t : ℝ) :=
  ∀ n : ℕ, ∀ (p : ℤ) (q : ℕ), 0 < q → (q:ℝ) ≤ (t^(2^n))^C →
    1 < |t^(2^n)-(p:ℝ)/q| * (t^(2^n))^D

theorem test_dyadic_measure (ha : Word a) (hp : EventuallyPeriodic a) (C : ℕ) :
    ∃ D : ℕ, ∀ t, Test a t → ∀ n : ℕ, ∀ (p : ℤ) (q : ℕ), 0 < q → (q:ℝ) ≤ (t^(2^n))^C →
      1 < |t^(2^n)-(p:ℝ)/q| * (t^(2^n))^D := by
  obtain ⟨D,hD⟩ := algebraic_measure ha hp (C+2) 1
  refine ⟨D,?_⟩
  intro t ht n p q hq hl
  have hx := (size (test_data ha ht) n).2.1
  have hu : 1 ≤ t^(2^n) := by linarith
  by_contra! bad
  have he := (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hu)).trans bad
  apply (hD t ht n _ (Small.rational _ hq _)).not_ge bad
  · have hh := abs_sub_abs_le_abs_sub ((p:ℝ)/q) (t^(2^n))
    rw [abs_sub_comm,abs_of_nonneg (zero_le_one.trans hu)] at hh
    exact le_trans (by nlinarith : |(p:ℝ)/q| ≤ (t^(2^n))^2) (pow_le_pow_right₀ hu (by omega))
  exact hl.trans (pow_le_pow_right₀ hu (by omega))

lemma periodic_cycle (r : ℕ) : EventuallyPeriodic (cycle r) := by
  refine ⟨0,8,by decide,fun i _ => ?_⟩
  rw [show i+8 = 8*1+i by omega,Wide.phase]

theorem cycles_measure (C : ℕ) :
    ∃ D, ∀ r < 3, ∀ t, Test (cycle r) t → Bound C D t := by
  choose D hD using fun r : Fin 3 =>
    test_dyadic_measure (properties r r.isLt).1 (periodic_cycle r) C
  refine ⟨Finset.univ.sup D,?_⟩
  intro r hr t ht n p q hq hl
  have hx := (size (test_data (properties r hr).1 ht) n).2.1
  exact (hD ⟨r,hr⟩ t ht n p q hq hl).trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (Finset.le_sup (f := D) (Finset.mem_univ (⟨r,hr⟩ : Fin 3))))
    (abs_nonneg _))

end
end OddGreedy.PowerTest.Windows
