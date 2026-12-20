import IntersectionNew
import FreshBridge

/-!
# Real-power tests for the upstream recursion

The exact upstream recursion deletes every chosen denominator. The
construction below verifies the choice against that changing set.
-/

namespace OddGreedy.PowerTest
open Filter Erdos282 Forced

/-- The denominator equations before imposing any size threshold.
Common factors in the state are allowed. -/
structure Path (a b : ℕ → ℕ) : Prop where
  proper : ∀ i, a i < b i
  odd : ∀ i, Odd (b i)
  div : ∀ i, a i ∣ b i + a (i+1)
  law : ∀ i, a i * b (i+1) = b i * (b i + a (i+1))

variable {a b : ℕ → ℕ} {x : ℚ}

lemma Chain.large (h : Word a) (hc : Chain a b) (i : ℕ) : 2*a i < b i := by
  have h₁ : 1 ≤ cap a i := (h.pos i).trans_le (h.bound i)
  have h₂ : cap a i ≤ cap a i ^ 3 := by
    simpa using (Nat.pow_le_pow_right h₁ (show 1 ≤ 3 by decide))
  have h₃ := (hc.adm i).1
  have := h.bound i
  omega

lemma Chain.path (h : Word a) (hc : Chain a b) : Path a b :=
  ⟨fun i => by have := hc.large h i; omega, fun i => (hc.adm i).2.1,
    fun i => (hc.adm i).2.2, hc.law⟩

lemma Path.label (h : Word a) (hp : Path a b) (i : ℕ) :
    ∃ d : ℕ, Odd d ∧ 3 ≤ d ∧ a i * d = b i + a (i+1) ∧ b (i+1) = b i * d := by
  obtain ⟨d,hd⟩ := hp.div i
  have he : b (i+1) = b i * d := by
    apply Nat.eq_of_mul_eq_mul_left (h.pos i)
    rw [hp.law,hd]
    ring
  have ho := hp.odd (i+1)
  rw [he] at ho
  have hn := ho.of_dvd_nat (dvd_mul_left _ _)
  refine ⟨d,hn,?_,hd.symm,he⟩
  have hd' : 1 < d := by
    by_contra! hh
    have := Nat.mul_le_mul_left (a i) hh
    have := hp.proper i
    omega
  have := Nat.odd_iff.mp hn
  omega

lemma Path.rate (h : Word a) (hp : Path a b) (i : ℕ) : (i+2)*a i < 2*b i := by
  induction i with
  | zero => simpa using Nat.mul_lt_mul_of_pos_left (hp.proper 0) (by decide : 0 < 2)
  | succ i ih =>
    obtain ⟨d,_,hd,_,he⟩ := hp.label h i
    rw [he]
    calc
      _ < (i+1+2)*(2*a i) := Nat.mul_lt_mul_of_pos_left (h.gap _) (by omega)
      _ ≤ 3*((i+2)*a i) := by nlinarith
      _ < 3*(2*b i) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ 2*(b i * d) := by nlinarith

lemma Path.fast (h : Word a) (hp : Path a b) {i : ℕ} (hi : 32 ≤ i) :
    16*b i ≤ b (i+1) := by
  obtain ⟨d,_,_,hd,he⟩ := hp.label h i
  have hh : 16 ≤ d := by
    by_contra! hh
    have h₁ := hp.rate h i
    have h₂ := Nat.mul_le_mul_right (a i) hi
    have h₃ := Nat.mul_le_mul_left (a i) hh.le
    rw [add_mul] at h₁
    omega
  rw [he,mul_comm]
  exact Nat.mul_le_mul_left _ hh

lemma Path.enter (h : Word a) (hp : Path a b) :
    ∃ m, 32 ≤ 8*m ∧ 128 * cap a (8*m) ^ 3 ≤ b (8*m) := by
  let W := fun i => 128 * cap a i ^ 3
  have hw (j : ℕ) : 2^j * W (32+j) ≤ W 32 * b (32+j) := by
    induction j with
    | zero =>
      have hb := hp.proper 32
      simpa using Nat.mul_le_mul_left (W 32) (show 1 ≤ b 32 by omega)
    | succ j ih =>
      have hh : W (32+j+1) = 8 * W (32+j) := by
        unfold W
        rw [cap_succ]
        ring
      rw [← Nat.add_assoc, hh, pow_succ]
      calc
        _ = 16 * (2 ^ j * W (32+j)) := by ring
        _ ≤ 16 * (W 32 * b (32+j)) := Nat.mul_le_mul_left _ ih
        _ = W 32 * (16 * b (32+j)) := by ring
        _ ≤ W 32 * b (32+j+1) := Nat.mul_le_mul_left _ (hp.fast h (by omega))
  let j := 8 * W 32
  have hh : W 32 ≤ 2^j := by
    have := Nat.lt_two_pow_self (n := j)
    omega
  refine ⟨4 + W 32, by omega, ?_⟩
  rw [show 8*(4+W 32) = 32+j by omega]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^j)
  exact (hw j).trans (Nat.mul_le_mul_right _ hh)

lemma Path.shift (h : Word a) (hp : Path a b) {s : ℕ} (hs : 32 ≤ s)
    (hl : 128 * cap a s ^ 3 ≤ b s) :
    Chain (fun i => a (s+i)) (fun i => b (s+i)) := by
  refine ⟨fun i => ⟨?_,hp.odd (s+i),hp.div (s+i)⟩,fun i => hp.law (s+i)⟩
  change 128 * cap (fun j => a (s+j)) i ^ 3 ≤ b (s+i)
  induction i with
  | zero =>
    simp only [cap, pow_zero, one_mul, Nat.add_zero]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h.bound s) _)) hl
  | succ i ih =>
    rw [cap_succ,← Nat.add_assoc]
    calc
      _ = 8 * (128 * cap (fun j => a (s+j)) i ^ 3) := by ring
      _ ≤ 16 * b (s+i) := Nat.mul_le_mul (by decide) ih
      _ ≤ b (s+i+1) := hp.fast h (by omega)

/-- Unreduced numerators absorb all cancellations in the reduced trace. -/
lemma path_of_failure (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (hf : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0)) :
    ∃ a b, Word a ∧ Path a b := by
  let u := fun i => U x (6+i)
  let v := fun i => V x (6+i)
  have hs (i : ℕ) : ∃ n g, Step (u i) (v i) (u (i+1)) (v (i+1)) n g :=
    (tail_info (ready_inf hx ho hf (by omega : 6 ≤ 6+i))).2.2
  have hu (i : ℕ) : 0 < u i :=
    lt_of_lt_of_le (by decide : 0 < 2) (two_inf hx ho hf (by omega))
  have huv (i : ℕ) : u i < v i :=
    (tail_info (ready_inf hx ho hf (by omega : 6 ≤ 6+i))).2.1
  choose d g hg using hs
  let G := fun i => ∏ j ∈ Finset.range i, g j
  have Gs (i : ℕ) : G (i+1) = G i * g i := Finset.prod_range_succ g i
  have Go (i : ℕ) : Odd (G i) := by
    induction i with
    | zero => simp [G]
    | succ i ih => rw [Gs]; exact ih.mul (hg i).odd.1
  have Gp (i : ℕ) : 0 < G i := (Go i).pos
  let a := fun i => G i * u i
  let b := fun i => G i * v i
  have he (i : ℕ) : a i * d i = b i + a (i+1) := by
    unfold a b
    rw [Gs,mul_assoc,(hg i).eq]
    ring
  refine ⟨a,b,⟨fun i => Nat.mul_pos (Gp i) (hu i),?_⟩,⟨
    fun i => Nat.mul_lt_mul_of_pos_left (huv i) (Gp i),
    fun i => (Go i).mul (hg i).ob,
    fun i => ⟨d i,(he i).symm⟩,?_⟩⟩
  · intro i
    unfold a
    rw [Gs, mul_assoc, mul_left_comm 2 (G i)]
    exact Nat.mul_lt_mul_of_pos_left (hg i).gap (Gp i)
  · intro i
    have hmul : b (i+1) = b i * d i := by
      unfold b
      rw [Gs,mul_assoc,← (hg i).eq',mul_assoc]
    rw [hmul,← he]
    ring

/-- The integer equations force the actual deleted-set recursion. -/
noncomputable def state (a b : ℕ → ℕ) (i : ℕ) : ℚ := (a i : ℚ) / b i

lemma Chain.state_bounds (h : Word a) (hc : Chain a b) (i : ℕ) :
    state a b i ∈ Set.Ioo 0 1 ∧ Odd (state a b i).den ∧
      num (state a b i) ≤ a i := by
  have ha := h.pos i
  have hb := (hc.path h).proper i
  have hb' : 0 < b i := by omega
  have hd : (state a b i).den ∣ b i := by
    have hh := Rat.den_dvd (a i) (b i)
    rw [Rat.divInt_eq_div,Int.cast_natCast,Int.cast_natCast] at hh
    exact Int.ofNat_dvd.mp hh
  have hn : num (state a b i) ∣ a i := by
    have hh := Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd (a i)
      (show (b i : ℤ) ≠ 0 by exact_mod_cast hb'.ne'))
    rw [Rat.divInt_eq_div,Int.cast_natCast,Int.cast_natCast, Int.natAbs_natCast] at hh
    exact hh
  refine ⟨⟨by unfold state; positivity,?_⟩,((hc.path h).odd i).of_dvd_nat hd,
    Nat.le_of_dvd ha hn⟩
  exact (div_lt_one (by positivity : (0:ℚ) < b i)).mpr (by exact_mod_cast hb)

lemma Chain.actual (h : Word a) (hc : Chain a b) (t i : ℕ) {S : Set ℕ}
    (hs : Fresh S (state a b i)) :
    rem S (state a b i) t = state a b (i+t+1) := by
  induction t generalizing i S with
  | _ =>
    obtain ⟨d,hd,hd3,he,he'⟩ := (hc.path h).label h i
    have ha := h.pos i
    have hb := (hc.path h).proper i
    have hc' := h.pos (i+1)
    have hr : 1/state a b i = (b i : ℚ) / a i := by
      simp [state]
    have hd0 : 1/state a b i ≤ d := by
      rw [hr,div_le_iff₀ (by positivity)]
      rw [mul_comm]
      exact_mod_cast (show b i ≤ a i * d by omega)
    have hh : pick S (state a b i) = d := by
      have hl := hs.least.2.2 _ hd hd0
      have hu := hs.least.2.1
      rw [hr,div_le_iff₀ (by positivity),mul_comm] at hu
      norm_cast at hu
      have ho := Nat.odd_iff.mp hs.least.1
      have ho' := Nat.odd_iff.mp hd
      by_contra hn
      have hh := Nat.mul_le_mul_left (a i)
          (show pick S (state a b i) + 2 ≤ d by omega)
      rw [mul_add,mul_comm (a i) 2] at hh
      have := h.gap i
      omega
    have hn : state a b i - 1/d = state a b (i+1) := by
      have hd' : (d : ℚ) ≠ 0 := by positivity
      have hb' : (b i : ℚ) ≠ 0 := by exact_mod_cast (show b i ≠ 0 by omega)
      have heq : (a i : ℚ) * d = b i + (a (i+1) : ℚ) := by exact_mod_cast he
      unfold state
      rw [he', Nat.cast_mul]
      field_simp
      linarith
    first
    | rw [rem,greedyUnitFractionRem,if_neg (not_le.mpr (hc.state_bounds h i).1.1)]
      change state a b i - 1/pick S (state a b i) = state a b (i+1)
      rw [hh,hn]
    | rename_i t ih
      rw [rem_succ (hc.state_bounds h i).1.1,hh,hn,show i+(t+1)+1=i+1+t+1 by omega]
      apply ih
      have hlt : (d : ℚ) < 1 / state a b (i+1) := by
        simp only [state,one_div,inv_div,he',Nat.cast_mul]
        rw [lt_div_iff₀ (by positivity)]
        exact_mod_cast (show d * a (i+1) < b i * d by
          rw [mul_comm]
          apply Nat.mul_lt_mul_of_pos_right _ (by omega)
          have := hc.large h i
          have := h.gap i
          omega)
      refine ⟨fun n hn => hs.odd n hn.1,?_,?_,(hc.state_bounds h _).2.1⟩
      · intro k hk he
        exact ⟨hs.avail k hk (by linarith),fun hx => by
          have heq : k = d := hx
          rw [heq] at he
          exact hlt.not_ge he⟩
      · have h' := hs.small
        have hp : 0 < (1:ℚ)/d := by positivity
        linarith

lemma Chain.initial (h : Word a) (hc : Chain a b) (t : ℕ) :
    greedyUnitFractionRem {n | Odd n} (state a b 0) t = state a b (t+1) := by
  have hf : Fresh {n | Odd n} (state a b 0) := by
    have hl := hc.large h 0
    have hb : 0 < b 0 := by omega
    refine ⟨fun n hn => hn,fun n hn _ => hn,?_,(hc.state_bounds h 0).2.1⟩
    have hh : state a b 0 < 1/2 := by
      unfold state
      rw [div_lt_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
      exact_mod_cast hl
    linarith
  simpa using hc.actual h t 0 hf

lemma Chain.failure (h : Word a) (hc : Chain a b) :
    ¬ (greedyUnitFractionRem {n | Odd n} (state a b 0) =ᶠ[atTop] 0) := by
  intro hf
  obtain ⟨i,hi⟩ := eventually_atTop.mp hf
  have he : greedyUnitFractionRem {n | Odd n} (state a b 0) i = 0 := hi i le_rfl
  rw [hc.initial h i] at he
  exact (hc.state_bounds h (i+1)).1.1.ne' he

/-- The full open problem is equivalent to an explicit exclusion for scaled powers. -/
theorem unrestricted :
    (type_of% @Erdos282.erdos_282) ↔ ∀ a, Word a → ∀ t, ¬ Hits a t := by
  constructor
  · rintro H a h t ht
    obtain ⟨b,hc⟩ := Hits.chain h ht
    exact hc.failure h (H (hc.state_bounds h 0).1 (hc.state_bounds h 0).2.1)
  · intro H x hx ho
    by_contra hf
    obtain ⟨a,b,h,hp⟩ := path_of_failure hx ho hf
    obtain ⟨m,hm,he⟩ := hp.enter h
    have hw : Word (fun i => a (8*m+i)) :=
      ⟨fun i => h.pos _,fun i => h.gap _⟩
    obtain ⟨t,ht⟩ := (hp.shift h hm he).hits hw
    exact H _ hw t ht

theorem word_ok : Word word := by
  have hh : ∀ j < 8, 0 < word j ∧ word (j+1) < 2 * word j := by
    intro j hj
    interval_cases j <;> decide
  have hh' (i : ℕ) : 0 < word i ∧ word (i+1) < 2 * word i := by
    have h := hh (i%8) (by omega)
    unfold word at *
    rw [Nat.mod_mod,show (i%8+1)%8 = (i+1)%8 by omega] at h
    exact h
  exact ⟨fun i => (hh' i).1,fun i => (hh' i).2⟩

lemma word_cap (i : ℕ) : word i ≤ 16 := by
  unfold word
  split <;> decide

/-- Exact single-real-parameter reformulation at the ceiling of sixteen. -/
theorem sixteen :
    (∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → Odd x.den → (∃ T, ∀ i ≥ T, U x i ≤ 16) →
      greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0) ↔
    ∀ t : ℝ, ¬ Hits word t := by
  constructor
  · rintro H t ht
    obtain ⟨b,hc⟩ := Hits.chain word_ok ht
    apply hc.failure word_ok
    refine H (hc.state_bounds word_ok 0).1 (hc.state_bounds word_ok 0).2.1 ⟨0,?_⟩
    intro i _
    unfold U
    rw [hc.initial word_ok i]
    exact (hc.state_bounds word_ok _).2.2.trans (word_cap _)
  · intro H x hx ho hT
    by_contra hf
    obtain ⟨T,hT⟩ := hT
    obtain ⟨s,_,_,hs⟩ := forced_word hx ho hf hT
    have hp : Path word (fun i => V x (s+i)) := by
      refine ⟨?_,hs.odd,hs.div,hs.law⟩
      intro i
      rw [← hs.cycle i]
      exact (tail_info (ready_inf hx ho hf (by omega : 6 ≤ s+i))).2.1
    obtain ⟨m,hm,he⟩ := hp.enter word_ok
    have hc := hp.shift word_ok hm he
    have heq : (fun i => word (8*m+i)) = word := by
      funext i
      unfold word
      rw [show (8*m+i)%8 = i%8 by omega]
    rw [heq] at hc
    obtain ⟨t,ht⟩ := hc.hits word_ok
    exact H t ht

end OddGreedy.PowerTest

#print axioms OddGreedy.PowerTest.unrestricted
#print axioms OddGreedy.PowerTest.sixteen
