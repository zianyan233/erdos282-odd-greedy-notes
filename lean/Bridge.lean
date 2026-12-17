import FormalConjectures.ErdosProblems.«282»

/-!
An arithmetic equivalence for Erdős #282.
The argument proves that the recurrence, including optional cancellation,
follows the greedy definition with previously used denominators excluded.
No infinite sequence satisfying these hypotheses is constructed here.
-/

namespace OddTrace
open Erdos282 Filter

structure Trace (a b n g : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < a i
  small : ∀ i, 2 * a i < b i
  odd : ∀ i, Odd (n i)
  factor : ∀ i, 0 < g i
  gap : ∀ i, g i * a (i+1) < 2 * a i
  num : ∀ i, b i + g i * a (i+1) = a i * n i
  den : ∀ i, g i * b (i+1) = b i * n i

variable {a b n g : ℕ → ℕ}

private theorem rise (h : Trace a b n g) (i : ℕ) : n i < n (i+1) := by
  have hn : 0 < n i := by obtain ⟨k,hk⟩ := h.odd i; omega
  have lt := Nat.mul_lt_mul_of_pos_right ((h.gap i).trans (h.small i)) hn
  rw [← h.den i, mul_assoc] at lt
  have l : a (i+1) * n i < b (i+1) := Nat.lt_of_mul_lt_mul_left lt
  have l' : a (i+1) * n i < a (i+1) * n (i+1) := by
    rw [← h.num (i+1)]
    omega
  exact Nat.lt_of_mul_lt_mul_left l'

private theorem choice (h : Trace a b n g) (i : ℕ) (A : Set ℕ)
    (sub : ∀ m ∈ A, Odd m) (mem : n i ∈ A) :
    sInf {m | m ∈ A ∧ 1 / ((a i : ℚ) / b i) ≤ m} = n i := by
  have ha : (0 : ℚ) < a i := by exact_mod_cast h.pos i
  have test (m : ℕ) : 1 / ((a i : ℚ) / b i) ≤ m ↔ b i ≤ a i * m := by
    rw [one_div_div, div_le_iff₀ ha, mul_comm]
    norm_cast
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨mem, (test _).mpr (by rw [← h.num i]; omega)⟩
  · intro m hm
    have he := (test m).mp hm.2
    obtain ⟨u, hu⟩ := sub m hm.1
    obtain ⟨v, hv⟩ := h.odd i
    by_contra! hlt
    have hle : m + 2 ≤ n i := by omega
    have bad := Nat.mul_le_mul_left (a i) hle
    rw [mul_add, ← h.num i] at bad
    have hg := h.gap i
    omega

private theorem step (h : Trace a b n g) (i : ℕ) :
    (a i : ℚ) / b i - 1 / n i = (a (i+1) : ℚ) / b (i+1) := by
  have hb : (0 : ℚ) < b i := by exact_mod_cast (by have := h.small i; omega : 0 < b i)
  have hc : (0 : ℚ) < b (i+1) := by
    exact_mod_cast (by have := h.small (i+1); omega : 0 < b (i+1))
  have hn : (0 : ℚ) < n i := by
    exact_mod_cast (by obtain ⟨k,hk⟩ := h.odd i; omega : 0 < n i)
  have hu : (b i : ℚ) + g i * (a (i+1) : ℚ) = a i * (n i : ℚ) := by
    exact_mod_cast h.num i
  have hv : (g i : ℚ) * b (i+1) = b i * (n i : ℚ) := by
    exact_mod_cast h.den i
  field_simp
  linear_combination -(b (i+1) : ℚ) * hu + (a (i+1) : ℚ) * hv

theorem replay (h : Trace a b n g) (t i : ℕ) (A : Set ℕ)
    (sub : ∀ m ∈ A, Odd m) (mem : ∀ j, i ≤ j → n j ∈ A) :
    greedyUnitFractionRem A ((a i : ℚ) / b i) t =
      (a (i+t+1) : ℚ) / b (i+t+1) := by
  have inc : StrictMono n := strictMono_nat_of_lt_succ (rise h)
  induction t generalizing i A with
  | zero =>
    have hx : (0 : ℚ) < (a i : ℚ) / b i := by
      have := h.pos i
      have hb : 0 < b i := by have := h.small i; omega
      positivity
    rw [greedyUnitFractionRem, if_neg hx.not_ge]
    simp only [choice h i A sub (mem _ le_rfl), Nat.add_zero]
    exact step h i
  | succ t ih =>
    have hx : (0 : ℚ) < (a i : ℚ) / b i := by
      have := h.pos i
      have hb : 0 < b i := by have := h.small i; omega
      positivity
    rw [greedyUnitFractionRem, if_neg hx.not_ge]
    simp only [choice h i A sub (mem _ le_rfl), step h i]
    rw [show i + t.succ + 1 = i + 1 + t + 1 by omega]
    apply ih (i+1) (A \ {n i}) (fun m hm => sub _ hm.1)
    intro j hj
    exact ⟨mem _ (by omega), (inc (show i < j by omega)).ne'⟩

/-- The implication is unconditional. Its first premise is the open construction. -/
theorem obstruction (h : Trace a b n g) (hb : Odd (b 0)) :
    ¬ (∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → Odd x.den →
      greedyUnitFractionRem {m | Odd m} x =ᶠ[atTop] 0) := by
  intro terminate
  have h0 := h.pos 0
  have hs := h.small 0
  have hb0 : 0 < b 0 := by omega
  have hlt : (a 0 : ℚ) / b 0 < 1 := by
    rw [div_lt_iff₀ (show (0 : ℚ) < b 0 by positivity), one_mul]
    exact_mod_cast (show a 0 < b 0 by omega)
  have hden : Odd ((a 0 : ℚ) / b 0).den := by
    apply hb.of_dvd_nat
    have he := Rat.den_dvd (a 0) (b 0)
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at he
    exact_mod_cast he
  have ht := terminate (x := (a 0 : ℚ) / b 0) ⟨by positivity, hlt⟩ hden
  obtain ⟨t,ht⟩ := eventually_atTop.mp ht
  have eq : greedyUnitFractionRem {m | Odd m} ((a 0 : ℚ) / b 0) t = 0 := ht t le_rfl
  rw [replay h t 0 {m | Odd m} (fun _ hm => hm) (fun j _ => h.odd j)] at eq
  have := h.pos (0+t+1)
  have hb' : 0 < b (0+t+1) := by have := h.small (0+t+1); omega
  exact (show (0 : ℚ) < (a (0+t+1) : ℚ) / b (0+t+1) by positivity).ne' eq

#print axioms replay
#print axioms obstruction

def Fails (A : Set ℕ) (x : ℚ) : Prop :=
  ¬ greedyUnitFractionRem A x =ᶠ[atTop] 0

private theorem Fails.pos {A : Set ℕ} {x : ℚ} (h : Fails A x) : 0 < x := by
  by_contra! hle
  apply h
  apply Eventually.of_forall
  intro t
  change greedyUnitFractionRem A x t = 0
  rw [greedyUnitFractionRem, if_pos hle]

private theorem Fails.next {A : Set ℕ} {x : ℚ} {m : ℕ} (h : Fails A x)
    (least : sInf {k | k ∈ A ∧ 1 / x ≤ k} = m) :
    Fails (A \ {m}) (x - 1 / m) := by
  intro hj
  obtain ⟨t,ht⟩ := eventually_atTop.mp hj
  apply h
  apply eventually_atTop.mpr
  refine ⟨t+1, ?_⟩
  rintro (_|k) hk
  · omega
  change greedyUnitFractionRem A x (k+1) = 0
  rw [greedyUnitFractionRem, if_neg h.pos.not_ge]
  simp only [least]
  exact ht k (by omega)

private structure State where
  a : ℕ
  b : ℕ
  A : Set ℕ
  pos : 0 < a
  small : 2 * a < b
  sub : ∀ m ∈ A, Odd m
  avail : ∀ m : ℕ, Odd m → b ≤ a*m → m ∈ A
  bad : Fails A ((a : ℚ) / b)

private theorem successor (s : State) :
    ∃ t : State, ∃ m : ℕ, Odd m ∧ t.a < 2*s.a ∧
      s.b + t.a = s.a*m ∧ t.b = s.b*m := by
  let U := {m : ℕ | Odd m ∧ s.b ≤ s.a*m}
  have hu : U.Nonempty := by
    have := s.pos
    exact ⟨2*s.b+1, ⟨s.b, rfl⟩, by nlinarith⟩
  let m := sInf U
  have hm : Odd m ∧ s.b ≤ s.a*m := Nat.sInf_mem hu
  have hs := s.small
  have ha := s.pos
  have hb : 0 < s.b := by omega
  have h3 : 3 ≤ m := by
    by_contra! h
    have := Nat.mul_le_mul_left s.a (show m ≤ 2 by omega)
    omega
  let c := s.a*m - s.b
  have eq : s.b + c = s.a*m := Nat.add_sub_of_le hm.2
  have hg : c < 2*s.a := by
    by_contra! h
    obtain ⟨r,hr⟩ := hm.1
    have he : m - 2 ∈ U := by
      refine ⟨⟨r-1, by omega⟩, ?_⟩
      rw [Nat.mul_sub]
      omega
    have hle : m ≤ m-2 := Nat.sInf_le he
    omega
  have test (j : ℕ) : 1 / ((s.a : ℚ) / s.b) ≤ j ↔ s.b ≤ s.a * j := by
    rw [one_div_div, div_le_iff₀ (show (0 : ℚ) < s.a by positivity), mul_comm]
    norm_cast
  have least : sInf {j | j ∈ s.A ∧ 1 / ((s.a : ℚ) / s.b) ≤ j} = m := by
    apply IsLeast.csInf_eq
    refine ⟨⟨s.avail m hm.1 hm.2, (test m).mpr hm.2⟩, ?_⟩
    intro j hj
    exact Nat.sInf_le (s := U) ⟨s.sub j hj.1, (test j).mp hj.2⟩
  have hnext := s.bad.next least
  have hq : (s.a : ℚ) / s.b - 1 / m = (c : ℚ) / ((s.b*m : ℕ) : ℚ) := by
    have hq' : (s.b : ℚ) + c = (s.a : ℚ)*m := by exact_mod_cast eq
    have hm' : 0 < m := by omega
    push_cast
    field_simp
    linarith
  rw [hq] at hnext
  have hc : 0 < c := by
    have := hnext.pos
    by_contra! h
    simp [show c = 0 by omega] at this
  have ht : 2*c < s.b*m := by nlinarith
  have avail : ∀ j : ℕ, Odd j → s.b*m ≤ c*j → j ∈ s.A \ {m} := by
    intro j hj hj'
    have hjm : m < j := by
      by_contra! h
      nlinarith
    exact ⟨s.avail j hj (hm.2.trans (Nat.mul_le_mul_left _ hjm.le)), hjm.ne'⟩
  exact ⟨⟨c, s.b*m, s.A \ {m}, hc, ht, fun j hj => s.sub j hj.1, avail, hnext⟩,
    m, hm.1, hg, eq, rfl⟩

def InfiniteTrace : Prop :=
  ∃ a b n : ℕ → ℕ, Trace a b n (fun _ => 1) ∧ Odd (b 0)

private theorem from_state (s : State) (hb : Odd s.b) : InfiniteTrace := by
  choose next m hm using successor
  let seq : ℕ → State := Nat.rec s (fun _ t => next t)
  refine ⟨fun i => (seq i).a, fun i => (seq i).b, fun i => m (seq i),
    ?_, hb⟩
  refine ⟨fun i => (seq i).pos, fun i => (seq i).small, fun i => (hm (seq i)).1,
    fun _ => Nat.zero_lt_one, ?_, ?_, ?_⟩
  · intro i
    rw [one_mul]
    exact (hm (seq i)).2.1
  · intro i
    rw [one_mul]
    exact (hm (seq i)).2.2.1
  · intro i
    rw [one_mul]
    exact (hm (seq i)).2.2.2

private structure Prefix (m : ℕ) (A : Set ℕ) (x : ℚ) : Prop where
  lower : 3 ≤ m
  sub : ∀ k ∈ A, Odd k ∧ (k = 1 ∨ m ≤ k)
  cover : ∀ k, Odd k → m ≤ k → k ∈ A
  lt : x < 1
  den : Odd x.den
  bad : Fails A x

private theorem prefix_step {m : ℕ} {A : Set ℕ} {x : ℚ}
    (no : ¬ InfiniteTrace) (h : Prefix m A x) (hm : Odd m) :
    Prefix (m+2) (A \ {m}) (x - 1 / m) := by
  have hx := h.bad.pos
  have hl := h.lower
  have hm' : (0 : ℚ) < m := by positivity
  have elig : 1 / x ≤ m := by
    by_contra! hgap
    apply no
    let a := x.num.toNat
    let b := x.den
    have ha := Rat.num_pos.mpr hx
    have ha' : 0 < a := by unfold a; omega
    have eq : (a : ℚ)/b = x := by
      have he : (a : ℤ) = x.num := Int.toNat_of_nonneg ha.le
      rw [← Int.cast_natCast, he]
      exact Rat.num_div_den x
    rw [← eq, one_div_div, lt_div_iff₀ (show (0 : ℚ) < a by positivity)] at hgap
    have hg : m*a < b := by exact_mod_cast hgap
    have hs : 2*a < b := by nlinarith
    have avail : ∀ k, Odd k → b ≤ a*k → k ∈ A := by
      intro k hk hb
      apply h.cover k hk
      by_contra! hkm
      nlinarith
    exact from_state ⟨a, b, A, ha', hs, fun k hk => (h.sub k hk).1,
      avail, by rw [eq]; exact h.bad⟩ h.den
  have least : sInf {k | k ∈ A ∧ 1/x ≤ k} = m := by
    apply IsLeast.csInf_eq
    refine ⟨⟨h.cover m hm le_rfl, elig⟩, ?_⟩
    intro k hk
    rcases (h.sub k hk.1).2 with he|he
    · subst k
      have hc := (div_le_iff₀ hx).mp hk.2
      norm_num at hc
      exact (h.lt.not_ge hc).elim
    · exact he
  have hbad := h.bad.next least
  have hsub : ∀ k ∈ A \ {m}, Odd k ∧ (k = 1 ∨ m+2 ≤ k) := by
    intro k hk
    obtain ⟨ho,hk'⟩ := h.sub k hk.1
    refine ⟨ho, ?_⟩
    have hne : k ≠ m := hk.2
    obtain ⟨u, hu⟩ := ho
    obtain ⟨v, hv⟩ := hm
    omega
  have cov : ∀ k, Odd k → m+2 ≤ k → k ∈ A \ {m} := by
    intro k hk hmk
    exact ⟨h.cover k hk (by omega), show k ≠ m by omega⟩
  have hunit : Odd (1 / (m : ℚ)).den := by
    apply hm.of_dvd_nat
    have he := Rat.den_dvd 1 m
    rw [Rat.divInt_eq_div, Int.cast_one, Int.cast_natCast] at he
    exact_mod_cast he
  exact ⟨by omega, hsub, cov,
    (sub_lt_self x (show (0 : ℚ) < 1 / m by positivity)).trans h.lt,
    (h.den.mul hunit).of_dvd_nat (Rat.sub_den_dvd _ _), hbad⟩

/-- A reformulation of the exact statement using only natural numbers,
    with a strict smallness inequality and no cancellation. -/
theorem reduction :
    (∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → Odd x.den →
      greedyUnitFractionRem {m | Odd m} x =ᶠ[atTop] 0) ↔ ¬ InfiniteTrace := by
  constructor
  · rintro ht ⟨a,b,n,h,hb⟩
    exact obstruction h hb ht
  intro no x hx hd
  by_contra bad
  have h3 : Prefix 3 {k | Odd k} x := by
    refine ⟨by decide, ?_, fun _ k _ => k, hx.2, hd, bad⟩
    intro k hk
    refine ⟨hk, ?_⟩
    obtain ⟨u, hu⟩ := (show Odd k from hk)
    omega
  have h5 := prefix_step no h3 (by decide)
  have h7 := prefix_step no h5 (by decide)
  have h9 := prefix_step no h7 (by decide)
  have h11 := prefix_step no h9 (by decide)
  have h13 := prefix_step no h11 (by decide)
  have h15 := prefix_step no h13 (by decide)
  have h17 := prefix_step no h15 (by decide)
  have hp := h17.bad.pos
  norm_num at hp
  linarith [hx.2]

#print axioms reduction

theorem reduction_exact : (type_of% @Erdos282.erdos_282) ↔ ¬ InfiniteTrace := reduction

#print axioms reduction_exact
end OddTrace
