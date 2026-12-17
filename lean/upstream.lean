import eleven
import forced_word

/-!
# Independent aperiodicity obstructions for the upstream recursion

Compile with `bash proofs/check.sh` so Lean can see the two local modules.
-/

open Filter Erdos282

namespace OddGreedy.Forced

open OddGreedy.Secants.Sixteen

/-- In a putative infinite run eventually at or below 16, even the
modulo-4 stream on odd phases, the modulo-11 stream on phases 2 and 6,
and the modulo-13 stream on phases 0 and 4
must separately escape every proposed period. -/
theorem upstream_aperiodic {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    (h : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0))
    {T : ℕ} (hT : ∀ i ≥ T, U x i ≤ 16) :
    ∃ s, max 6 T + 14 ≤ s ∧ s ≤ max 6 T + 22 ∧
        (∀ i, U x (s+i) = a i) ∧
        (∀ N m, 0 < m → ∃ i ≥ N, Odd i ∧ V x (s+i) % 4 ≠ V x (s+i+8*m) % 4) ∧
        (∀ N m, 0 < m → ∃ i ≥ N, i%4 = 2 ∧ V x (s+i) % 11 ≠ V x (s+i+8*m) % 11) ∧
        (∀ N m, 0 < m → ∃ i ≥ N, i%4 = 0 ∧ V x (s+i) % 13 ≠ V x (s+i+8*m) % 13) := by
  obtain ⟨s,ht,hb,hs⟩ := forced_word hx hx_den h hT
  let v (i : ℕ) := V x (s+i)
  have ho : Orbit v := ⟨hs.law,hs.div⟩
  refine ⟨s,ht,hb,hs.cycle,?_,?_,?_⟩
  · intro N m hm
    simpa only [v, Nat.add_assoc] using two_aperiodic ho.step hs.odd hs.strict N m hm
  · intro N m hm
    simpa only [v, Nat.add_assoc] using eleven_aperiodic ho hs.strict N m hm
  · intro N m hm
    simpa only [v, Nat.add_assoc] using thirteen_aperiodic ho hs.strict N m hm

/-- A global condition on the denominator residues sufficient for
termination under the eventual ceiling of sixteen. -/
theorem terminates_of_periodic_den {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    {T : ℕ} (hT : ∀ i ≥ T, U x i ≤ 16) {p m N : ℕ} (hp : p = 4 ∨ p = 11 ∨ p = 13) (hm : 0 < m)
    (hper : ∀ i ≥ N, V x i % p = V x (i+m) % p) :
    greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0 := by
  by_contra h
  obtain ⟨s,_,_,_,h₁,h₂,h₃⟩ := upstream_aperiodic hx hx_den h hT
  have iter (i : ℕ) (hi : N ≤ i) (k : ℕ) : V x i % p = V x (i+k*m) % p := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact ih.trans (hper _ (by omega))
  rcases hp with rfl|rfl|rfl
  · obtain ⟨i,hi,_,hne⟩ := h₁ N m hm
    exact hne (iter _ (by omega) 8)
  · obtain ⟨i,hi,_,hne⟩ := h₂ N m hm
    exact hne (iter _ (by omega) 8)
  · obtain ⟨i,hi,_,hne⟩ := h₃ N m hm
    exact hne (iter _ (by omega) 8)


/-- Eventual periodicity of the denominator residues modulo M. -/
def PeriodicMod (v : ℕ → ℕ) (M : ℕ) : Prop :=
  ∃ N m : ℕ, 0 < m ∧ ∀ i ≥ N, v i ≡ v (i+m) [MOD M]

lemma periodic_odd {v : ℕ → ℕ} (hv : Orbit v) {M : ℕ} (hM : 0 < M)
    (h₂ : Odd M) (h₁₁ : ¬11 ∣ M) (h₁₃ : ¬13 ∣ M) : PeriodicMod v M := by
  have hc : ∀ i, Nat.Coprime M (a i) := by
    intro i
    have hall : Nat.Coprime M (2^4 * 11 * 13) :=
      (((Nat.coprime_two_left.mpr h₂).symm.pow_right 4).mul_right
        ((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr h₁₁).symm).mul_right
        ((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr h₁₃).symm
    apply Nat.Coprime.of_dvd_right _ hall
    unfold a
    split <;> decide
  let f (i : ℕ) : Fin M := ⟨v (8*i) % M, Nat.mod_lt _ hM⟩
  obtain ⟨i,j,hij,hf⟩ : ∃ i j, i < j ∧ f i = f j :=
    Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := f) (fun _ => Set.mem_univ _)
  have same : ∀ k, v (8*i+k) ≡ v (8*j+k) [MOD M] := by
    intro k
    induction k with
    | zero => exact congrArg Fin.val hf
    | succ k ih =>
      have hi := hv.step (8*i+k)
      have hj := hv.step (8*j+k)
      simp only [gap, Nat.add_assoc, a_shift] at hi hj
      apply Nat.ModEq.cancel_left_of_coprime (hc k).gcd_eq_one
      rw [hi, hj]
      exact ih.mul (ih.add_right _)
  refine ⟨8*i,8*(j-i),by omega,?_⟩
  intro k hk
  have he := same (k - 8*i)
  rwa [show 8*i+(k-8*i) = k by omega, show 8*j+(k-8*i) = k+8*(j-i) by omega] at he

lemma periodic_good {v : ℕ → ℕ} (hv : Orbit v) (odd : ∀ i, Odd (v i))
    {M : ℕ} (h₄ : ¬4 ∣ M) (h₁₁ : ¬11 ∣ M) (h₁₃ : ¬13 ∣ M) : PeriodicMod v M := by
  by_cases hM : Odd M
  · exact periodic_odd hv (by omega) hM h₁₁ h₁₃
  rw [Nat.odd_iff] at hM
  have hodd : Odd (M/2) := Nat.odd_iff.mpr (by omega)
  obtain ⟨N,m,hm,he⟩ := periodic_odd hv (M := M/2) (by omega) hodd (by omega) (by omega)
  refine ⟨N,m,hm,?_⟩
  intro i hi
  rw [show M = 2*(M/2) by omega,
    ← Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr hodd)]
  exact ⟨(Nat.odd_iff.mp (odd i)).trans (Nat.odd_iff.mp (odd _)).symm,he i hi⟩

/-- Exact classification of the eventual periodicity spectrum. The
hypothesis concerns a single nonterminating rational orbit. -/
theorem denominator_spectrum {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (hx_den : Odd x.den)
    (h : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0))
    {T : ℕ} (hT : ∀ i ≥ T, U x i ≤ 16) (M : ℕ) :
    PeriodicMod (V x) M ↔ (¬4 ∣ M) ∧ (¬11 ∣ M) ∧ (¬13 ∣ M) := by
  constructor
  · rintro ⟨N,m,hm,he⟩
    have ht (p : ℕ) (hp : p = 4 ∨ p = 11 ∨ p = 13) : ¬p ∣ M := by
      intro hd
      exact h (terminates_of_periodic_den hx hx_den hT hp hm (N := N)
        (fun i hi => (he i hi).of_dvd hd))
    exact ⟨ht 4 (by simp), ht 11 (by simp), ht 13 (by simp)⟩
  · rintro ⟨h₄,h₁₁,h₁₃⟩
    obtain ⟨s,_,_,hs⟩ := forced_word hx hx_den h hT
    have ho : Orbit (fun i => V x (s+i)) := ⟨hs.law,hs.div⟩
    obtain ⟨N,m,hm,he⟩ := periodic_good ho hs.odd h₄ h₁₁ h₁₃
    refine ⟨s+N,m,hm,?_⟩
    intro i hi
    have hv := he (i-s) (by omega)
    change V x (s+(i-s)) ≡ V x (s+(i-s+m)) [MOD M] at hv
    rwa [← Nat.add_assoc, show s+(i-s)=i by omega] at hv

end OddGreedy.Forced

#check type_of% @Erdos282.erdos_282
#print axioms OddGreedy.Forced.upstream_aperiodic
#print axioms OddGreedy.Forced.terminates_of_periodic_den
#print axioms OddGreedy.Forced.denominator_spectrum
