import Spacing

/-!
# An alternative on the original remainder sequence
-/

namespace OddGreedy.PowerTest.Signal
open OddAudit OddSynthesis Burn Finset

set_option maxHeartbeats 1800000

def CubicLoss (a b : ℕ → ℕ) :=
  ∀ C N : ℕ, ∃ i ≥ N, ∃ r ≥ N, r.Prime ∧ r ∣ b i ∧ ¬ r ∣ b (i+1) ∧ C*a (i+1)^3 < a i

def SparseIntervals (a b d : ℕ → ℕ) :=
  ∃ K g, Trace a b d g ∧ ∀ N L : ℕ, ∃ p l m j q,
    p.Prime ∧ N ≤ p ∧ N ≤ l ∧ Band a b d g p l m ∧ Spaced a d p l m K ∧
    BreakAt d l m L j q ∧ N ≤ a j ∧ a j < K*q

variable {x : ℚ} {s : ℕ}

/-- Either the cubic endpoint fails by unbounded factors at losses
of arbitrarily large primes, or entire long blocks exhibit quadratic
spacing between choice primes and a linear lower bound on each prime. -/
theorem alternative (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ i, A x s (i+1) ≤ A x s i+3) (hu : ¬ ∃ M, ∀ i, A x s i ≤ M) :
    CubicLoss (A x s) (B x s) ∨
    SparseIntervals (A x s) (B x s) (OddProjective.label x s) := by
  by_cases c : CubicLoss (A x s) (B x s)
  · exact Or.inl c
  right
  unfold CubicLoss at c
  push Not at c
  obtain ⟨C,R,floor'⟩ := c
  obtain ⟨g,h,all⟩ := upstream_bands hx ho hs rise hu
  refine ⟨gapK C,g,h,?_⟩
  intro N L
  obtain ⟨H,hH,force⟩ := both_classes 0 0 L
  obtain ⟨p,l,m,hl,hp,pp,blk⟩ := all (H+400*gapK C+20*R+N)
  have space := band_gap (N := R) (C := C) h rise hu floor' blk pp (by omega) (by omega)
  obtain ⟨j,q,hb⟩ := break_in_band h blk (force h rise blk pp (by omega))
  have lj : l ≤ j := by have := hb.1; omega
  have lev := (blk.level j lj hb.2.1.le).1
  have big : 300*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p (by omega)
  have pick' := hb.2.2.2.2
  exact ⟨p,l,m,j,q,pp,by omega,by omega,blk,space,hb,by omega,
    (space.2 j lj hb.2.1 q pick'.1 pick'.2.1).2⟩

lemma product_ones {D : ℕ → ℕ} {S : Finset ℕ} {n : ℕ}
    (ones : ∀ k ∈ S, D (n+k)%3 = 1) : windowProd D S n ≡ 1 [MOD 3] := by
  have h : (∏ k ∈ S, D (n+k)) ≡ (∏ _k ∈ S, (1:ℕ)) [MOD 3] :=
    Nat.ModEq.prod fun k hk => ones _ hk
  rwa [prod_const_one] at h

/-- Every nonempty product of shifted choices changes from 1 to 2
at any prescribed positive lag on some arbitrarily high window. -/
theorem high_products (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den) (hs : 6 ≤ s)
    (rise : ∀ i, A x s (i+1) ≤ A x s i+3) (hu : ¬ ∃ M, ∀ i, A x s i ≤ M)
    (S : Finset ℕ) (ne : S.Nonempty) (N t : ℕ) (ht : 0 < t) :
    let D := OddProjective.label x s
    ∃ n ≥ N, (∀ i, n ≤ i → i ≤ n+t+S.max' ne → N ≤ A x s i) ∧
      windowProd D S n%3 = 1 ∧ windowProd D S (n+t)%3 = 2 := by
  let m := S.max' ne
  let D := OddProjective.label x s
  obtain ⟨j,q,lo,high,pre,dj,_⟩ := climb_prime hx ho hs rise hu (N+3*(t+m)) (t+m)
  let n := j-(t+m)
  have eq : n+t+m=j := by unfold n; omega
  have le (k) (hk : k ∈ S) : k ≤ m := le_max' _ _ hk
  refine ⟨n,by omega,?_,?_,?_⟩
  · intro i hi hi'
    change i ≤ n+t+m at hi'
    have a := walk (n := n) (fun j _ => rise j) hi (show i ≤ j by omega)
    omega
  · exact product_ones (D := D) (S := S) (n := n)
      (fun k hk => pre _ (by unfold n; omega) (by have := le _ hk; omega))
  · have lower : windowProd D (S.erase m) (n+t) ≡ 1 [MOD 3] := by
      apply product_ones
      intro k hk
      obtain ⟨diff,hk⟩ := mem_erase.mp hk
      exact pre _ (by unfold n; omega) (by have := le _ hk; omega)
    have hm : m ∈ S := max'_mem _ _
    change (∏ k ∈ S, D (n+t+k))%3=2
    rw [← prod_erase_mul _ _ hm,eq,Nat.mul_mod,show D j%3=2 from dj]
    change windowProd D (S.erase m) (n+t)%3 * 2 %3 = 2
    rw [show windowProd D (S.erase m) (n+t)%3 = 1 from lower]

end OddGreedy.PowerTest.Signal
