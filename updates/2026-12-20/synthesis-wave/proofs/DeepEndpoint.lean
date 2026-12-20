import DeepBudget

/-!
# Endpoint criteria with a bounded number of distinct lost primes

A bound per cut gives a permanent divisor after a sufficiently late cut.
Its totient saves enough positions to include the endpoint slope.
-/

open Finset Filter Erdos282 OddAudit OddAudit.GeminiLogLog OddGreedy.Burn
namespace OddGreedy.Deep
variable {a b d g E : ℕ → ℕ} {p q C N s F H K : ℕ} {x : ℚ}

theorem of_pairs (h : Trace a b d g)
    (jump : ∀ i ≥ N, a i % 2 = 1 →
      q*(a (i+2)-a i) ≤ p*ll (peak a (i+2))+C+q*(E (i+2)-E i)) :
    Advances a E p q C N := by
  intro j hj oj
  let i := j-2
  have e : j = i+2 := by unfold i; omega
  have alt := parity_alt h i
  have alt' := parity_alt h (i+1)
  rw [show i+1+1 = i+2 by omega] at alt'
  rw [e] at oj ⊢
  have oi : a i%2 = 1 := by omega
  exact ⟨i,by omega,oi,jump i (by omega) oi⟩

theorem of_singles (h : Trace a b d g) (mono : Monotone E)
    (jump : ∀ i ≥ N, q*(a (i+1)-a i) ≤ p*ll (peak a (i+1))+C+q*(E (i+1)-E i)) :
    Advances a E (2*p) q (2*C) N := by
  apply of_pairs h
  intro i hi _
  have j₁ := jump i hi
  have j₂ := jump (i+1) (by omega)
  rw [show i+1+1 = i+2 by omega] at j₂
  have ep := mono (show i ≤ i+1 by omega)
  have ep' := mono (show i+1 ≤ i+2 by omega)
  have up := Nat.mul_le_mul_left p (ll_mono (peak_mono a (show i+1 ≤ i+2 by omega)))
  have add := Nat.mul_le_mul_left q
    (show a (i+2)-a i ≤ (a (i+1)-a i)+(a (i+2)-a (i+1)) by omega)
  rw [mul_add] at add
  rw [show E (i+2)-E i = (E (i+1)-E i)+(E (i+2)-E (i+1)) by omega, mul_add q,mul_assoc]
  omega

theorem permanent (hx : x ∈ Set.Ioo 0 1)
    (bad : ¬ (greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0))
    (few : ∀ n T, N ≤ n → n ≤ T → (leaks (B x s) n T).card ≤ K) :
    ∃ m ≥ N, ∃ D > 1, ∀ j ≥ m, D ∣ B x s j := by
  classical
  let t := N+s+K+49+x.num.toNat
  have large : s+3*t+49+x.num.toNat ≤ 2^t := by
    have le : 4 ≤ t := by unfold t; omega
    have := four_mul le
    unfold t at *
    omega
  have rk := rank hx bad large
  let S := (B x s (3*t)).primeFactors
  have many : K < S.card := by change s+3*t+1 ≤ S.card+t+11 at rk; unfold t at *; omega
  have late : N ≤ 3*t := by unfold t; omega
  refine ⟨3*t,late,?_⟩
  by_contra! miss
  have gone (p) (hp : p ∈ S) := miss p (Nat.prime_of_mem_primeFactors hp).one_lt
  choose! f hf out using gone
  let T := 3*t + S.sup f
  have sub : S ⊆ leaks (B x s) (3*t) T := by
    intro p hp
    have le : f p ≤ S.sup f := Finset.le_sup hp
    exact mem_filter.mpr ⟨hp,f p,hf p hp,by unfold T; omega,out p hp⟩
  exact many.not_ge ((card_le_card sub).trans (few _ _ late (Nat.le_add_right _ _)))

theorem bounded_endpoint (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (mono : Monotone E) (adv : Advances (A x s) E 2 1 C N)
    (pay : Affordable (A x s) E F H N)
    (few : ∀ n T, N ≤ n → n ≤ T → (leaks (B x s) n T).card ≤ K) :
    ∃ M, ∀ i, A x s i ≤ M := by
  by_contra hu
  obtain ⟨m,late,D,hd,base⟩ := permanent hx (survives hu) few
  have rate : 2*D.totient+2*0*D < 2*1*D := by have := Nat.totient_lt D hd; omega
  apply hu
  apply bounded (C := C+K) (F := F) (H := H) hx ho hs (by omega) (by decide) rate base mono
  · intro j hj oj
    obtain ⟨i,ij,oi,up⟩ := adv j (by omega) oj
    exact ⟨i,ij,oi,by omega⟩
  · intro n T hn ht _
    have := few n T (late.trans hn) ht
    omega
  exact fun T ht => pay T (late.trans ht)

theorem no_leaks (h : Trace a b d g) (inc : ∀ i, a i ≤ a (i+1)) (n T : ℕ) :
    (leaks b n T).card ≤ 0 := by
  classical
  apply Nat.le_of_eq
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro p mem
  obtain ⟨hp,j,hj,_,no⟩ := mem_filter.mp mem
  exact no ((Nat.dvd_of_mem_primeFactors hp).trans
    (den_dvd_of_le h (uncancelled_of_mono h inc) hj))

theorem free (a : ℕ → ℕ) (N : ℕ) : Affordable a (fun _ => 0) 1 0 N := by
  intro T _ _
  simp

theorem monotone_two_endpoint (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (inc : ∀ i, A x s i ≤ A x s (i+1))
    (jump : ∀ i ≥ N, A x s i % 2 = 1 →
      A x s (i+2)-A x s i ≤ 2*ll (A x s i)+C) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨_,_,h⟩ := upstream hx ho bad hs
  apply runs_unbounded h (fun _ => ⟨0,fun i _ _ => inc i⟩)
  apply bounded_endpoint (C := C) hx ho hs (show Monotone (fun _ : ℕ => (0 : ℕ)) from monotone_const) _ (free _ N)
    (K := 0) (fun n T _ _ => no_leaks h inc n T)
  apply of_pairs h
  intro i hi oi
  have := jump i hi oi
  have := ll_mono (to_peak (A x s) (show i ≤ i+2 by omega))
  omega

theorem monotone_endpoint (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (inc : ∀ i, A x s i ≤ A x s (i+1))
    (jump : ∀ i ≥ N, A x s (i+1)-A x s i ≤ ll (A x s i)+C) :
    greedyUnitFractionRem {j | Odd j} x =ᶠ[atTop] 0 := by
  by_contra bad
  obtain ⟨_,_,h⟩ := upstream hx ho bad hs
  apply runs_unbounded h (fun _ => ⟨0,fun i _ _ => inc i⟩)
  apply bounded_endpoint (C := 2*C) hx ho hs (show Monotone (fun _ : ℕ => (0 : ℕ)) from monotone_const) _ (free _ N)
    (K := 0) (fun n T _ _ => no_leaks h inc n T)
  apply of_singles (p := 1) h monotone_const
  intro i hi
  have := jump i hi
  have := ll_mono (to_peak (A x s) (show i ≤ i+1 by omega))
  omega

end OddGreedy.Deep
