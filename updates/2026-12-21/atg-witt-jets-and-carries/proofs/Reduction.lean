import Candidates

/-!
# Unrestricted measured, two-jet and support reduction of Erdős 282

The cutoff can be arbitrarily large in both branches. All hypotheses
about a candidate are consequences of a passing test or of the restart
theorem. The original deletion recursion appears on the left via its type.
-/
namespace OddGreedy.PowerTest.Unified
open Box42 Jets Returns Forced Filter Erdos282
noncomputable section
set_option maxHeartbeats 2000000

variable {r : ℕ} {t : ℝ}

lemma cycle_restart (hr : r < 5) (ht : Test (cycle r) t) (T : ℝ) :
    ∃ z > T, Test (cycle r) z := by
  obtain ⟨N,hN⟩ := exists_nat_gt T
  have ha := (properties r hr).1
  have h := test_data ha ht
  let b := witness (cycle r) t
  let v i := b (8*N+i)
  have hp := shifted_path (h.chain.path ha) N
  have hv : Test (cycle r) (wave (cycle r) (8*N) t / (1:ℕ)) :=
    divide_test ha ha h.chain ht.1 h.close (by decide : 0 < 1)
      (s := 8*N) (v := v) (fun i => by simp [Box42.phase,v,b]) hp.odd hp.div
  have hl := large_wave ha ht (8*N) 1 (by decide) (ha.pos _)
  exact ⟨_,hN.trans_le (le_trans (by exact_mod_cast (show N ≤ 8*N by omega)) hl),hv⟩

def HighExclusion (T : ℝ) :=
  ∀ t : ℝ, T < t → Transcendental ℚ t → ∀ k : ℕ, 43 ≤ k → k ≤ ⌊t⌋₊ →
    256*k^3+2 ≤ nearest t →
    let a := symbols t k
    (a 0).Coprime (a 1) →
    (∀ N, ∃ i ≥ N, 43 ≤ primitiveSymbol a i) →
    Profile a t → ¬Test a t

def CycleExclusion (T : ℝ) :=
  ∀ r < 5, ∀ t : ℝ, T < t → CycleCandidate r t → ¬Test (cycle r) t

/-- The entire branch of bounded primitive symbols with any real cutoff. -/
theorem forty_two_measured (T : ℝ) : TerminatesThrough 42 ↔ CycleExclusion T := by
  rw [five_transcendental (by decide : 40 ≤ 42) le_rfl]
  constructor
  · exact fun H r hr t _ hc => H r hr t hc.global.trans
  intro H r hr t _ ht
  obtain ⟨z,hz,hv⟩ := cycle_restart hr ht T
  exact H r hr z hz (candidate hr hv) hv

lemma exclude_restarts {a : ℕ → ℕ} {T : ℝ} (H : HighExclusion T)
    (ha : Word a) (hf : ∀ N, ∃ i ≥ N, 43 ≤ primitiveSymbol a i) (ht : Test a t) : False := by
  obtain ⟨N,hN⟩ := exists_nat_gt T
  obtain ⟨s,hs,hk⟩ := hf N
  obtain ⟨u,hu,hc,h₀,hn,hv⟩ := restart ha ht s
  let z := wave a s t / ((a s).gcd (a (s+1)):ℝ)
  have hz : Hits u z := (test_iff hu).mp hv
  have ht' : T < z := hN.trans_le ((Nat.cast_le.mpr hs).trans
    (large_wave ha ht s _ (Nat.gcd_pos_of_pos_left _ (ha.pos s))
      (Nat.le_of_dvd (ha.pos s) (Nat.gcd_dvd_left _ _))))
  have he : symbols z (u 0) = u := by
    funext i
    rw [symbols,hz.decode_eq hu]
  have hg := profile hu hv
  have hm : 256 * u 0 ^ 3 + 2 ≤ nearest z := by
    simpa [cap,wave_zero,z] using (hg.alignment 0).2
  have hh := H z ht' hg.trans (u 0) (by rwa [h₀]) (hz.search_limit hu) hm
  rw [he] at hh
  refine hh hc ?_ hg hv
  intro n
  obtain ⟨j,hj,hj'⟩ := hf (s+n)
  exact ⟨j-s,by omega,by rwa [hn,Nat.add_sub_of_le (by omega : s ≤ j)]⟩

/-- Main equivalence. The high branch retains the recurrent and
periodic prime-support constraints and all the direct slice exclusions. -/
theorem unrestricted_measured_jets (T : ℝ) :
    (type_of% @Erdos282.erdos_282) ↔ CycleExclusion T ∧ HighExclusion T := by
  rw [unrestricted_round_three_support]
  constructor
  · rintro ⟨hs,hl⟩
    refine ⟨fun r hr t _ hc => hs r hr t hc.global.trans,?_⟩
    intro t _ ht k hk hkt _ _ hc hf hg
    exact hl t ht k hk hkt hg.word hc hf (fun s p hp per =>
      ⟨(hg.support.1 s p hp per).1,fun N hn => ((hg.support.1 s p hp per).2 N hn).1⟩)
  rintro ⟨hs,hl⟩
  refine ⟨?_,fun _ _ _ _ _ ha _ hf _ ht => exclude_restarts hl ha hf ht⟩
  intro r hr t _ ht
  obtain ⟨z,hz,hv⟩ := cycle_restart hr ht T
  exact hs r hr z hz (candidate hr hv) hv

/-- A check at a single positive return, expressed entirely in terms of
the starting integer. It includes both unadjusted denominator valuations. -/
def ReturnJet (r z j : ℕ) :=
  let n := 8*(j+1)
  let D := tangent r n z
  let H := second r n z
  let C := Jets.loss r (digits r z) (j+1)
  let R := rate r ^ (j+1)
  (value r n z).den = 1 ∧ (D/C).den = R ∧ D.den = R / Nat.gcd C R ∧
    padicValNat (prime r) D.den = (j+1)*Jets.order r ∧
    padicValNat (prime r) H.den + defect r = 2*((j+1)*Jets.order r)

lemma return_jet (hr : r < 5) {b : ℕ → ℕ} (h : Path (cycle r) b) (j : ℕ) :
    ReturnJet r (b 0) j := by
  obtain ⟨hv,hd⟩ := path_jet hr h (j+1)
  exact ⟨hv,hd,by rw [digits_eq hr h]; exact raw_den hr h _,double_pole hr h j⟩

theorem two_jet_iff (hr : r < 5) {z : ℕ} (hz : peak r < z) :
    Legal r z ↔ Odd z ∧ z.Coprime (cycle r 0) ∧ ∀ N, ∃ j ≥ N, ReturnJet r z j := by
  constructor
  · rintro ⟨b,rfl,h⟩
    exact ⟨h.odd 0,pathLocal hr h 0,fun N => ⟨N,le_rfl,return_jet hr h N⟩⟩
  rintro ⟨ho,hc,h⟩
  refine (legal_iff hr hz).mpr ⟨ho,hc,fun N => ?_⟩
  obtain ⟨j,hj,hu⟩ := h N
  exact ⟨j+1,by omega,hu.1,hu.2.1⟩

/-- Equivalent low branch with a finite failure certificate for each
integer. The additional search cutoff M may be as large as desired. -/
def IntegerExclusion (M : ℕ) :=
  ∀ r < 5, ∀ z ≥ max M (floorB r), Odd z → z.Coprime (cycle r 0) →
    ∃ j, ¬ReturnJet r z j

theorem integer_iff (T : ℝ) (M : ℕ) : CycleExclusion T ↔ IntegerExclusion M := by
  constructor
  · intro H r hr z hz ho hc
    by_contra! hv
    have hl := (two_jet_iff hr ((floor_peak hr).trans_le ((le_max_right _ _).trans hz))).mpr
      ⟨ho,hc,fun N => ⟨N,le_rfl,hv N⟩⟩
    obtain ⟨t,ht⟩ := legal_has_test hr hl
    obtain ⟨x,hx,hu⟩ := cycle_restart hr ht T
    exact H r hr x hx (candidate hr hu) hu
  intro H r hr t _ _ ht
  have ha := (properties r hr).1
  have h := (test_data ha ht).chain
  let i := max M (floorB r)
  have hi : i ≤ OddGreedy.PowerTest.Dyadic.point (witness (cycle r) t) i := (increasing hr h).id_le i
  have hp := shifted_path (h.path ha) i
  obtain ⟨j,hj⟩ := H r hr _ hi (hp.odd 0) (pathLocal hr hp 0)
  exact hj (return_jet hr hp j)

theorem unrestricted_integer_jets (T : ℝ) (M : ℕ) :
    (type_of% @Erdos282.erdos_282) ↔ IntegerExclusion M ∧ HighExclusion T := by
  rw [unrestricted_measured_jets T,integer_iff T M]

end
end OddGreedy.PowerTest.Unified
