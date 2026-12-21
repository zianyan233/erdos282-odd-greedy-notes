import Orbit

/-! Exact lengths via a preserved square modulus and a prescribed terminal divisor. -/
namespace OddGreedy.Descent
open Erdos282 DirectSlices Filter

def Exact (A : Set ℕ) (a b n : ℕ) : Prop :=
  ∀ t : ℕ, greedyUnitFractionRem A ((a : ℚ)/b) t = 0 ↔ n ≤ t

theorem Exact.finishes {A a b n} (h : Exact A a b n) :
    greedyUnitFractionRem A ((a : ℚ)/b) =ᶠ[atTop] 0 :=
  eventually_atTop.mpr ⟨n, fun t ht => (h t).mpr ht⟩

theorem Frame.close {A L a b} (f : Frame A L a b) (h : a ∣ b) : Exact A a b 0 := by
  obtain ⟨k,rfl⟩ := h
  have ha := f.pos
  have hk : L < k := Nat.lt_of_mul_lt_mul_left f.fresh
  have ho := f.odd.of_dvd_nat (dvd_mul_left k a)
  have he : (a : ℚ) / (a*k : ℕ) = 1 / (k : ℚ) := by
    rw [Nat.cast_mul]
    field_simp
  intro t
  rw [he, greedy_one_step_above f.above ho hk t]
  simp

/-- The invariant costs only a square of the common multiple, independently
of the number of divisions. The next numerator is a + j throughout. -/
theorem Frame.ladder {A L a b p j M n} (f : Frame A L a b) (hj : 0 < j) (hja : j < a)
    (hm : ∀ i : ℕ, 0 < i → i < p → 2*i ∣ M)
    (hz : M*M ∣ (a-j)*(b+j)) (hp : p = a+n*j) (hd : p ∣ b) : Exact A a b n := by
  induction n generalizing A L a b with
  | zero =>
    simp only [zero_mul,add_zero] at hp
    subst p
    exact f.close hd
  | succ n ih =>
    have hap : a < p := by rw [hp,Nat.succ_mul]; omega
    have hk : a-j ∣ M := (dvd_mul_left _ 2).trans (hm _ (by omega) (by omega))
    have ht : M ∣ b+j := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < a-j)
      ((mul_dvd_mul hk (dvd_refl M)).trans hz)
    obtain ⟨u,hu⟩ := (hm a f.pos hap).trans ht
    let d := 2*u+1
    have ho : Odd d := ⟨u,rfl⟩
    have he : b+(a+j) = a*d := by
      calc b+(a+j) = (b+j)+a := by ring
           _ = a*d := by rw [hu]; dsimp [d]; ring
    have hstep : a*(b*d+j) = (a-j)*(b+j) + (b+j)*(b+j) := by
      calc
        a*(b*d+j) = b*(a*d)+a*j := by ring
        _ = (a-j)*(b+j)+(b+j)*(b+j) := by
          rw [← he, Nat.sub_mul]
          have hL := Nat.sub_add_cancel (Nat.mul_le_mul_right (b+j) hja.le)
          nlinarith
    have hz' : M*M ∣ (a+j-j)*(b*d+j) := by
      rw [Nat.add_sub_cancel,hstep]
      exact dvd_add hz (mul_dvd_mul ht ht)
    obtain ⟨fn,_,hne,hs⟩ := f.advance ho he (by omega) (by omega)
    have hnext := ih fn (by omega) hz' (by rw [hp, Nat.succ_mul]; omega)
      (dvd_mul_of_dvd_left hd d)
    intro t
    cases t with
    | zero => simp [hne]
    | succ t => rw [hs,hnext t, Nat.succ_le_succ_iff]

def base (p : ℕ) := 2 * (Finset.Ico 1 p).lcm id

theorem base_dvd {p i : ℕ} (hi : 0 < i) (hip : i < p) : 2*i ∣ base p :=
  mul_dvd_mul (dvd_refl 2) (Finset.dvd_lcm (f := id) (Finset.mem_Ico.mpr ⟨hi,hip⟩))

theorem base_factorial (p : ℕ) : base p ∣ 2 * (p-1).factorial := by
  refine mul_dvd_mul (dvd_refl 2) (Finset.lcm_dvd ?_)
  intro i hi
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
  exact Nat.dvd_factorial h1 (by change i ≤ p-1; omega)

theorem base_pos (p : ℕ) : 0 < base p :=
  Nat.pos_of_dvd_of_pos (base_factorial p) (Nat.mul_pos (by decide) (Nat.factorial_pos _))

theorem base_coprime {p : ℕ} (hp : p.Prime) (h : 2 < p) :
    p.Coprime (base p * base p) := by
  have h2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun d =>
    h.not_ge (Nat.le_of_dvd (by decide) d)
  have hf : p.Coprime (p-1).factorial :=
    hp.coprime_iff_not_dvd.mpr (by rw [hp.dvd_factorial]; omega)
  have hb := (h2.mul_right hf).of_dvd_right (base_factorial p)
  exact hb.mul_right hb

theorem exact_ladder {a b p : ℕ} (ha : 2 ≤ a) (hap : a < p) (hs : 2*a < b)
    (hz : base p * base p ∣ b+1) (hd : p ∣ b) :
    Odd b ∧ a.Coprime b ∧ Exact {n | Odd n} a b (p-a) := by
  have hdv : 2*a ∣ b+1 := (base_dvd (by omega) hap).trans
    ((dvd_mul_right _ _).trans hz)
  have ho : Odd b := by
    have : 2 ∣ b+1 := (dvd_mul_right _ a).trans hdv
    rw [Nat.odd_iff]
    omega
  have hc : a.Coprime b := by
    have hv : a ∣ b+1 := (dvd_mul_left _ _).trans hdv
    exact Nat.coprime_of_dvd fun q hq hqa hqb =>
      hq.not_dvd_one ((Nat.dvd_add_iff_right hqb).mpr (hqa.trans hv))
  exact ⟨ho,hc,(Frame.start (by omega) ho hs).ladder (j := 1) (p := p) (M := base p)
    (by decide) (by omega) (fun _ h1 h2 => base_dvd h1 h2)
    (dvd_mul_of_dvd_right hz _) (by rw [mul_one]; omega) hd⟩

theorem ladder_progression {a p : ℕ} (ha : 2 ≤ a) (hp : p.Prime) (hap : a < p) :
    ∃ r : ℕ, ∀ k : ℕ, let b := r + p*(base p*base p)*k;
                       2*a < b ∧ Odd b ∧ a.Coprime b ∧ p ∣ b ∧
                       base p*base p ∣ b+1 ∧ Exact {n | Odd n} a b (p-a) := by
  let m := base p*base p
  have hm : 0 < m := Nat.mul_pos (base_pos _) (base_pos _)
  let x := Nat.chineseRemainder (base_coprime hp (by omega : 2 < p)) 0 (m-1)
  refine ⟨x.val + p*m*2, fun k => ?_⟩
  let b := x.val + p*m*2 + p*m*k
  have hs : 2*a < b := by
    have := Nat.mul_le_mul_left p hm
    dsimp [b]
    omega
  have hd : p ∣ b := dvd_add (dvd_add (Nat.modEq_zero_iff_dvd.mp x.prop.1)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hx : m ∣ x.val + 1 := by
    have he := x.prop.2.add_right 1
    rw [Nat.sub_add_cancel hm] at he
    exact Nat.modEq_zero_iff_dvd.mp (he.trans Nat.modulus_modEq_zero)
  have hz : m ∣ b+1 := by
    rw [show b+1 = (x.val+1) + p*m*(2+k) by dsimp [b]; ring]
    exact dvd_add hx (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨ho,hco,hf⟩ := exact_ladder ha hap hs hz hd
  exact ⟨hs,ho,hco,hd,hz,hf⟩

theorem unbounded_exact {a : ℕ} (ha : 2 ≤ a) (H N B : ℕ) (hH : 0 < H) :
    ∃ b n : ℕ, B < b ∧ 2*a < b ∧ Odd b ∧ a.Coprime b ∧ H ∣ b+1 ∧ N < n ∧
      Exact {m | Odd m} a b n := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (a+H+N+B+1)
  obtain ⟨r,hr⟩ := ladder_progression ha hpr (by omega)
  obtain ⟨hs,ho,hco,hd,hz,hf⟩ := hr 0
  exact ⟨_,p-a,lt_of_lt_of_le (by omega : B < p) (Nat.le_of_dvd (by omega) hd),
    hs,ho,hco,((dvd_mul_left H 2).trans (base_dvd hH (by omega : H < p))).trans
      ((dvd_mul_right _ _).trans hz), by omega, hf⟩

end OddGreedy.Descent
