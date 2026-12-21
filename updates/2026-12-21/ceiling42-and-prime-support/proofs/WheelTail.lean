import PhaseSupport

/-!
# The normalized word on a passing tail

The existential normalization from `Period` is made explicit so that
the prime divisors can be read from the original word. A bounded
subsequence already suffices for stabilization of the adjacent gcd.
-/

namespace OddGreedy.PowerTest.Period

variable {a b : ℕ → ℕ} {s p : ℕ} {t : ℝ}

def adjacent (a : ℕ → ℕ) (i : ℕ) := Nat.gcd (a i) (a (i+1))

lemma adjacent_pos (ha : Word a) (i : ℕ) : 0 < adjacent a i :=
  Nat.gcd_pos_of_pos_left _ (ha.pos i)

lemma adjacent_dvd (hb : Path a b) (i : ℕ) : adjacent a i ∣ b i := by
  apply (Nat.dvd_add_iff_left (Nat.gcd_dvd_right (a i) _)).mpr
  exact (Nat.gcd_dvd_left _ _).trans (hb.div i)

lemma adjacent_mono (ha : Word a) (hb : Path a b) : Monotone (adjacent a) := by
  apply monotone_nat_of_le_succ
  intro i
  apply Nat.le_of_dvd (adjacent_pos ha _)
  obtain ⟨d,_,_,_,hd⟩ := hb.label ha i
  have hh : adjacent a i ∣ b (i+1) := by
    rw [hd]
    exact dvd_mul_of_dvd_left (adjacent_dvd hb i) d
  have h := Nat.gcd_dvd_right (a i) (a (i+1))
  exact Nat.dvd_gcd h ((Nat.dvd_add_iff_right hh).mpr (h.trans (hb.div (i+1))))

lemma fixed_wheel (ha : Word a) (hb : Path a b) {G : ℕ} (hf : ∀ i, adjacent a i = G) :
    Wheel (fun i => a i / adjacent a i) := by
  have hg : 0 < G := hf 0 ▸ adjacent_pos ha 0
  have go : Odd G := (hb.odd 0).of_dvd_nat (hf 0 ▸ adjacent_dvd hb 0)
  let u i := a i / adjacent a i
  have hu (i) : a i = G * u i := by
    unfold u
    rw [← hf i]
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  change Wheel u
  constructor
  · intro i
    exact Nat.pos_of_mul_pos_left (hu i ▸ ha.pos i : 0 < G * u i)
  · intro i
    have e : Nat.gcd (a i) (a (i+1)) = G := hf i
    rw [hu,hu,Nat.gcd_mul_left] at e
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.mul_left_cancel hg (by rw [e,mul_one]))
  · intro i
    obtain ⟨d,hd,_,he,_⟩ := hb.label ha i
    have h := congrArg (· % 2) he
    rw [hu,hu,Nat.mul_mod,Nat.odd_iff.mp hd,Nat.add_mod,Nat.odd_iff.mp (hb.odd i),
      Nat.mul_mod G,Nat.mul_mod G,Nat.odd_iff.mp go] at h
    omega
  · intro i
    obtain ⟨d,hd,_,he,he'⟩ := hb.label ha i
    obtain ⟨e,he₂,_,he'',_⟩ := hb.label ha (i+1)
    have h : a i*d^2 + a (i+2) = a (i+1)*(d+e) := by
      rw [mul_add,he'',he',pow_two,← mul_assoc,he]
      ring
    rw [hu,hu,hu,mul_assoc,← mul_add,mul_assoc] at h
    refine ⟨d,hd,?_⟩
    rw [Nat.mul_left_cancel hg h,mul_comm]
    exact Nat.mul_dvd_mul dvd_rfl (hd.add_odd he₂).two_dvd

lemma fixed_tail (ha : Word a) (hb : Path a b)
    (hf : ∀ i ≥ s, adjacent a i = adjacent a s) :
    Wheel (fun i => a (s+i) / adjacent a (s+i)) := by
  have hw : Word (fun i => a (s+i)) := ⟨fun _ => ha.pos _,fun _ => ha.gap _⟩
  have hv : Path (fun i => a (s+i)) (fun i => b (s+i)) :=
    ⟨fun _ => hb.proper _,fun _ => hb.odd _,fun _ => hb.div _,fun _ => hb.law _⟩
  exact fixed_wheel hw hv (G := adjacent a s) (fun i => hf (s+i) (by omega))

/-- On a periodic suffix the gcd is constant from its very first index. -/
theorem periodic_wheel (ha : Word a) (ht : Test a t) (hp : 0 < p)
    (per : ∀ i ≥ s, a (i+p) = a i) :
    Wheel (fun i => a (s+i) / adjacent a (s+i)) := by
  obtain ⟨b,hc⟩ := Hits.chain ha ((test_iff ha).mp ht)
  have hb := hc.path ha
  have hm := adjacent_mono ha hb
  apply fixed_tail ha hb
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have h : adjacent a (i+p) = adjacent a i := by
      unfold adjacent
      rw [per _ hi,show i+p+1 = i+1+p by omega,per _ (by omega)]
    exact (le_antisymm ((hm (show i+1 ≤ i+p by omega)).trans h.le)
      (hm (Nat.le_succ i))).trans ih

/-- The same conclusion holds eventually when some bounded set is visited
arbitrarily late. No bound on the intervening symbols is needed. -/
theorem recurrent_wheel (ha : Word a) (ht : Test a t) {B : ℕ}
    (visits : ∀ N, ∃ i ≥ N, a i ≤ B) :
    ∃ s, Wheel (fun i => a (s+i) / adjacent a (s+i)) := by
  classical
  obtain ⟨b,hc⟩ := Hits.chain ha ((test_iff ha).mp ht)
  have hb := hc.path ha
  have hm := adjacent_mono ha hb
  have bound (i) : adjacent a i ≤ B := by
    obtain ⟨j,hj,hb'⟩ := visits i
    exact (hm hj).trans ((Nat.le_of_dvd (ha.pos j) (Nat.gcd_dvd_left _ _)).trans hb')
  have hex : ∃ k, ∃ i, B - adjacent a i = k := ⟨_,0,rfl⟩
  obtain ⟨s,hs⟩ := Nat.find_spec hex
  refine ⟨s,fixed_tail ha hb ?_⟩
  intro i hi
  have := Nat.find_min' hex (show ∃ j, B - adjacent a j = B - adjacent a i from ⟨i,rfl⟩)
  have := hm hi
  have := bound i
  omega

end OddGreedy.PowerTest.Period
