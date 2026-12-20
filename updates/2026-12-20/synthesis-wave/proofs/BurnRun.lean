import BurnBarrier
import FourWindow
import RichRuns

/-!
# Last low point before a first crossing

The numerator may oscillate. From the last visit below two thirds of
the target up to the first crossing, every choice adds fresh primes.
-/

open Finset OddAudit
namespace OddGreedy.Burn

variable {a b d g : ℕ → ℕ} {n s T i j k l K M p q : ℕ}

theorem walk (rise : ∀ j ≥ n, a (j+1) ≤ a j + K)
    (hn : n ≤ i) (hi : i ≤ j) : a j ≤ a i + K*(j-i) := by
  induction j, hi using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [show j+1-i = j-i+1 by omega, Nat.mul_succ]
    have := rise j (by omega)
    omega

/-- The last low vertex is included among the uncancelled steps. -/
theorem stretch (h : Trace a b d g)
    (low : 3*a n ≤ 2*M) (pos : 0 < M) (hit : ∃ t ≥ n, M ≤ a t) :
    ∃ s T, n ≤ s ∧ s < T ∧ 3*a s ≤ 2*M ∧ M ≤ a T ∧
      (∀ j, n ≤ j → j < T → a j < M) ∧ ∀ j, s ≤ j → j < T → g j = 1 := by
  let T := Nat.find hit
  have hh : n ≤ T ∧ M ≤ a T := Nat.find_spec hit
  let V := (Icc n T).filter fun j => 3*a j ≤ 2*M
  have ne : V.Nonempty := ⟨n,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hh.1⟩,low⟩⟩
  let s := V.max' ne
  obtain ⟨hs,hl⟩ := mem_filter.mp (V.max'_mem ne)
  change 3*a s ≤ 2*M at hl
  have hs' : n ≤ s ∧ s ≤ T := mem_Icc.mp hs
  have lt : s < T := lt_of_le_of_ne hs'.2 fun he => by rw [he] at hl; omega
  have prior (j) (hj : n ≤ j) (ht : j < T) : a j < M :=
    lt_of_not_ge fun e => Nat.find_min hit ht ⟨by omega,e⟩
  refine ⟨s,T,hs'.1,lt,hl,hh.2,prior,?_⟩
  intro j hj ht
  have big : 2*M < 3*a (j+1) := by
    by_contra! le
    have aux : j+1 ≤ s := le_max' V _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,ht⟩,le⟩)
    omega
  apply Four.unit_cost h
  have := prior j (hs'.1.trans hj) ht
  omega

theorem multiply (h : Trace a b d g) (one : g i = 1) : b (i+1) = b i * d i := by
  simpa [one] using (h.step i).eq'.symm

theorem fresh (h : Trace a b d g) (one : g i = 1)
    (pp : p.Prime) (pd : p ∣ d i) : ¬ p ∣ b i := by
  intro pb
  have he := (h.step i).eq
  rw [one,one_mul] at he
  have dv : p ∣ a (i+1) :=
    (Nat.dvd_add_iff_right pb).mpr (he ▸ dvd_mul_of_dvd_right pd (a i))
  apply Nat.not_coprime_of_dvd_of_dvd pp.one_lt dv _ (h.step i).ce
  rw [multiply h one]
  exact dvd_mul_of_dvd_left pb _

theorem persist (h : Trace a b d g) (ones : ∀ j, s ≤ j → j < T → g j = 1)
    (hi : s ≤ i) (hij : i ≤ j) (hj : j ≤ T) : b i ∣ b j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j hj' ih =>
    rw [multiply h (ones j (by omega) hj)]
    exact dvd_mul_of_dvd_left (ih (by omega)) _

theorem enters (h : Trace a b d g) (ones : ∀ j, s ≤ j → j < T → g j = 1)
    (hi : s ≤ i) (hij : i < j) (hj : j ≤ T) (pd : p ∣ d i) : p ∣ b j := by
  apply dvd_trans _ (persist h ones (show s ≤ i+1 by omega) hij hj)
  rw [multiply h (ones i hi (by omega))]
  exact dvd_mul_of_dvd_right pd _

theorem different (h : Trace a b d g) (ones : ∀ j, s ≤ j → j < T → g j = 1)
    (hi : s ≤ i) (hij : i < j) (hj : j < T)
    (pp : p.Prime) (pd : p ∣ d i) (qd : q ∣ d j) : p ≠ q := by
  rintro rfl
  exact fresh h (ones j (by omega) hj) pp qd (enters h ones hi hij hj.le pd)

/-- No three different choices in the early part of a rise can
all have small factors, including the prime three. -/
theorem three (h : Trace a b d g)
    (rise : ∀ j ≥ s, a (j+1) ≤ a j + 3) (ones : ∀ j, s ≤ j → j < T → g j = 1)
    (hi : s ≤ i) (hij : i < j) (hjk : j < k) (hkl : k < l) (hlt : l ≤ T)
    (small : ∀ t, (t = i ∨ t = j ∨ t = k) →
       ∃ p, p.Prime ∧ p ∣ d t ∧ a l + 3*p^2 ≤ a T) : False := by
  obtain ⟨p,pp,pd,ps⟩ := small i (by simp)
  obtain ⟨q,pq,qd,qs⟩ := small j (by simp)
  obtain ⟨r,pr,rd,rs⟩ := small k (by simp)
  have pre {u t : ℕ} (ht : s ≤ t) (ht' : t < l) (pu : u.Prime) (ud : u ∣ d t) :
      3 ≤ u ∧ (3 < u → u ∈ Pressure.live b l T) := by
    have hu := Nat.odd_iff.mp ((h.step t).on'.of_dvd_nat ud)
    have := pu.two_le
    refine ⟨by omega,fun hl => Pressure.mem_live.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pu,enters h ones ht ht' hlt ud,((h.apos l).trans (h.proper l)).ne'⟩,hl,?_⟩⟩
    intro v hv hv'
    exact enters h ones ht (by omega) hv' ud
  have hp := pre hi (by omega) pp pd
  have hq := pre (by omega) (by omega) pq qd
  have hr := pre (by omega) hkl pr rd
  have hpq := different h ones hi hij (by omega) pp pd qd
  have hqr := different h ones (by omega) hjk (by omega) pq qd rd
  have hpr := different h ones hi (hij.trans hjk) (by omega) pp pd rd
  have pair {u v : ℕ} (hu : u ∈ Pressure.live b l T) (hv : v ∈ Pressure.live b l T)
      (ne : u ≠ v) (su : a l + 3*u^2 ≤ a T) (sv : a l + 3*v^2 ≤ a T) : False := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · have := Pressure.gain_live h (fun t ht _ => rise t (by omega)) le_rfl hlt hu hv lt
      nlinarith
    · have := Pressure.gain_live h (fun t ht _ => rise t (by omega)) le_rfl hlt hv hu lt
      nlinarith
  by_cases ep : p = 3
  · exact pair (hq.2 (by omega)) (hr.2 (by omega)) hqr qs rs
  by_cases eq : q = 3
  · exact pair (hp.2 (by omega)) (hr.2 (by omega)) hpr ps rs
  exact pair (hp.2 (by omega)) (hq.2 (by omega)) hpq ps qs

end OddGreedy.Burn
