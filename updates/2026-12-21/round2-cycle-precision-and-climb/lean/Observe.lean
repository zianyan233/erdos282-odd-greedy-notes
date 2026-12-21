import PrimeBands
import Classification

/-!
# Observations on the unmodified remainder sequence
-/

namespace OddGreedy.PowerTest.Signal
open OddAudit OddSynthesis Forced Box42 Erdos282 Filter Finset
set_option maxHeartbeats 1800000

lemma product_change {p : ℕ} {X : ℕ → ℕ} (hp : 0 < p) (ha : Unpredictable p X)
    (hc : ∀ i, p.Coprime (X i)) {S : Finset ℕ} (ne : S.Nonempty)
    (N t : ℕ) (ht : 0 < t) :
    ∃ i ≥ N, ¬ windowProd X S (i+t) ≡ windowProd X S i [MOD p] := by
  let f := fun j : ℕ => t+j
  let m := S.max' ne
  have le (k) (hk : k ∈ S) : k ≤ m := le_max' _ _ hk
  have mem : f m ∈ S.image f := mem_image_of_mem _ (max'_mem S ne)
  have hi : ∀ k ∈ S.image f, k ≤ f m := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact Nat.add_le_add_left (le _ hj) _
  obtain ⟨i,ni,bad⟩ := distinguish hp ha hc _ S mem hi
    (fun k hk => by have := le _ hk; unfold f; omega) N 1
  have inj : Function.Injective f := fun _ _ eq => Nat.add_left_cancel eq
  unfold windowProd at bad
  rw [one_mul,prod_image inj.injOn] at bad
  exact ⟨i,ni,by simpa only [windowProd,f,Nat.add_assoc] using bad⟩

lemma observed_eq {r : ℕ} {b d g : ℕ → ℕ} (hr : r < 5) (hb : Path (cycle r) b)
    (tr : OddAudit.Trace (cycle r) b d g) : d = choice r b := by
  funext i
  obtain ⟨_,h₁,h₂⟩ := label hr hb i
  have h₃ := (tr.step i).eq'
  rw [h₂,mul_left_comm] at h₃
  have he := Nat.eq_of_mul_eq_mul_left (bpos hr hb i) h₃
  have hn := (tr.step i).eq
  rw [he,mul_left_comm,h₁,mul_add] at hn
  have one : g i = 1 := Nat.eq_of_mul_eq_mul_right (bpos hr hb i)
    ((add_right_cancel hn).trans (one_mul _).symm)
  rwa [one,one_mul] at he

/-- At ceiling 42, nontermination forces changes in every
nonempty shifted product for every positive lag, in one fixed
power residue system attached to the trajectory. -/
theorem observe_42 {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (hf : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0))
    {T : ℕ} (ht : ∀ i ≥ T, U x i ≤ 42) :
    ∃ s ≥ T, ∃ r < 5, (∀ i, U x (s+i) = cycle r i) ∧
      ∀ S : Finset ℕ, S.Nonempty → ∀ N t : ℕ, 0 < t →
      ∃ i ≥ N, ¬ (windowProd (OddProjective.label x s) S (i+t))^exponent r ≡
        (windowProd (OddProjective.label x s) S i)^exponent r [MOD primeAt r] := by
  obtain ⟨s,hs,r,hr,eq,hb⟩ := forced_forty_two (T := T+6) hx ho hf
    (fun i hi => ht i (by omega))
  obtain ⟨g,tr,_⟩ := upstream_rounded hx ho (by omega : 6 ≤ s) hf
  have idA : A x s = cycle r := funext eq
  rw [idA] at tr
  have obs := observed_eq hr hb tr
  obtain ⟨ha,hc⟩ := raw_code hr hb
  refine ⟨s,by omega,r,hr,eq,?_⟩
  intro S ne N t ht'
  obtain ⟨i,hi,diff⟩ := product_change (info hr).1.pos ha hc ne N t ht'
  refine ⟨i,hi,?_⟩
  rw [obs]
  unfold windowProd at diff ⊢
  rwa [Finset.prod_pow,Finset.prod_pow] at diff

end OddGreedy.PowerTest.Signal
