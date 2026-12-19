import R2Gap
import UpstreamSource

/-!
# Prime-power restrictions directly on the upstream greedy remainders

A single cut is enough. The rise condition and unboundedness apply from
that cut onwards. No cancellation bound or estimate on the prime factors
of any future label appears in these statements.
-/

open Filter Erdos282 OddGreedy.Source OddGreedy.Crossing OddGreedy.Forced
namespace OddGreedy.Budget

variable {a b d g : ℕ → ℕ} {p k n : ℕ} {x : ℚ}

/-- A single large exponent gives a finite height obstruction. -/
theorem Orbit.power_limit (h : Orbit a b d g) (hp : p.Prime) (hl : 3 < p)
    (hk : 0 < k) (hb : p^k ∣ b 0) : p^(k+1) < a 0 + shortGain p := by
  have he : ∃ j, a 0 + shortGain p ≤ a j := by
    obtain ⟨j,_,hj⟩ := h.grow 0 (a 0 + shortGain p)
    exact ⟨j,hj⟩
  have tr := h.tr (Nat.find he)
  obtain ⟨j,hj,hd⟩ := tr.short_loss hp hl hk hb (Nat.find_spec he)
  have hs := lt_of_not_ge (Nat.find_min he hj)
  have hg := tr.gap j hj
  have hh := Nat.mul_le_mul_left (g j) (h.low (j+1))
  exact (Nat.le_of_dvd (tr.gpos j hj) hd).trans_lt (by omega)

/-- Start with any actual upstream remainder beyond the freshness
threshold where the stated future rise bound applies. -/
theorem upstream_orbit (hx : x ∈ Set.Ioo 0 1) (hden : Odd x.den)
    (h : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0)) (hn : 6 ≤ n)
    (hu : ∀ i ≥ n, U x (i+1) ≤ U x i + 3)
    (hg : ∀ N M, ∃ j ≥ N, M ≤ U x j) :
    ∃ d g, Orbit (fun i => U x (n+i)) (fun i => V x (n+i)) d g := by
  let a (i : ℕ) := U x (n+i)
  let b (i : ℕ) := V x (n+i)
  have hstep (i : ℕ) : ∃ d g, Step (a i) (b i) (a (i+1)) (b (i+1)) d g :=
    (tail_info (ready_inf hx hden h (show 6 ≤ n+i by omega))).2.2
  choose d g hs using hstep
  have htwo (i : ℕ) : 2 ≤ a i := two_inf hx hden h (show 6 ≤ n+i by omega)
  have hpar (i : ℕ) : (a i+a (i+1))%2=1 := by
    have he := congrArg (fun z => z%2) (hs i).eq
    simp only [Nat.mul_mod,Nat.add_mod,Nat.mod_mod,Nat.odd_iff.mp (hs i).on',
      Nat.odd_iff.mp (hs i).odd.1,Nat.odd_iff.mp (hs i).ob,one_mul,mul_one] at he
    omega
  refine ⟨d,g,?_,htwo,?_⟩
  · intro N
    have pref : Prefix a b d g N :=
      ⟨fun i _ => by have := htwo i; omega,
        fun i _ => by have := Nat.odd_iff.mp (hs i).ob; omega,
        fun i _ => (hs i).ab,
        fun i _ => by have := Nat.odd_iff.mp (hs i).on'; omega,
        fun i _ => by have := Nat.odd_iff.mp (hs i).odd.1; omega,
        fun i _ => (hs i).eq,fun i _ => (hs i).eq',fun i _ => (hs i).gap⟩
    exact ⟨pref,fun i _ => hu (n+i) (by omega),fun i _ => (hs i).on',
      fun i _ => (hs i).odd.1,fun i _ => hpar i⟩
  · intro N M
    obtain ⟨j,hj,hj'⟩ := hg (n+N) M
    exact ⟨j-n,by omega,by rwa [Nat.add_sub_of_le (by omega : n ≤ j)]⟩

/-- The sharp aligned gain test, the pair gap, and the collective
product bound on the reduced denominator of the very same remainder. -/
theorem upstream_bounds (hx : x ∈ Set.Ioo 0 1) (hden : Odd x.den)
    (h : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0)) (hn : 6 ≤ n)
    (hu : ∀ i ≥ n, U x (i+1) ≤ U x i + 3)
    (hg : ∀ N M, ∃ j ≥ N, M ≤ U x j) :
    (∀ p k : ℕ, p.Prime → 3 < p → 0 < k → p^k ∣ V x n →
      p^(k+1) < U x n + shortGain p) ∧
    (∀ p q k : ℕ, p.Prime → q.Prime → 64 ≤ p → p < q → U x n < p →
      0 < k → p^k ∣ V x n → q ∣ V x n → 2*p^k < q) ∧
    (∀ (S : Finset ℕ) (m : ℕ) (e : ℕ → ℕ),
      (∀ p ∈ S, p.Prime ∧ 14^m ≤ p) → 2 ≤ m →
      (∀ p ∈ S, e p ≤ (V x n).factorization p) →
      ∃ R E f, (∏ p ∈ S, p^(e p)) = R*E*(∏ p ∈ S, p^(f p)) ∧
        R^(2*m-1) ≤ (U x n)^m ∧ (E=1 ∨ (E ∈ S ∧ E.Prime)) ∧ f ≤ e ∧
        ∀ p ∈ S, ∀ q ∈ S, p < q → 0 < f p → 0 < f q → 2*p^(f p) < q) := by
  obtain ⟨d,g,ho⟩ := upstream_orbit hx hden h hn hu hg
  exact ⟨fun _ _ hp hl hk hb => ho.power_limit hp hl hk hb,
    fun _ _ _ hp hq hl hpq hn' hk hb hc => ho.gap (n:=0) hp hq hl hpq hn' hk hb hc,
    fun _ _ _ hl hm hv => ho.unconditional hl hm 0 hv⟩

end OddGreedy.Budget

#print axioms OddGreedy.Budget.Orbit.power_limit
#print axioms OddGreedy.Budget.upstream_orbit
#print axioms OddGreedy.Budget.upstream_bounds
