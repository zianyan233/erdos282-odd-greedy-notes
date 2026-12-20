import BurnRich
import BurnUpstream

/-!
# Simultaneous rich numerators and choices free of small primes

The cap K is arbitrary. Reserve enough future gain for the consecutive
CRT barrier while selecting a strictly ascending rich subinterval. Each
small choice prime increases the number of small denominator primes.
-/

open Finset Filter Erdos282 OddAudit OddSynthesis
namespace OddGreedy.Burn
variable {a b d g : ℕ → ℕ} {K k Y r v T i j : ℕ}

def small (b : ℕ → ℕ) (Y i : ℕ) := (b i).primeFactors.filter (· ≤ Y)

theorem small_mono (h : Trace a b d g) (dij : b i ∣ b j) : small b Y i ⊆ small b Y j := by
  intro p hp
  obtain ⟨mem,le⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors mem,
    (Nat.dvd_of_mem_primeFactors mem).trans dij,((h.apos j).trans (h.proper j)).ne'⟩,le⟩

theorem clean_piece (h : Trace a b d g) (ones : ∀ j, v ≤ j → j < v+K*r → g j = 1)
    (few' : (small b Y (v+K*r)).card < K) :
    ∃ u, v ≤ u ∧ u+r ≤ v+K*r ∧ ∀ j, u ≤ j → j < u+r → ∀ p, p.Prime → p ∣ d j → Y < p := by
  by_contra! fail
  have grows (l : ℕ) (hl : l ≤ K) : l ≤ (small b Y (v+l*r)).card := by
    induction l with
    | zero => exact Nat.zero_le _
    | succ l ih =>
      have lim := Nat.mul_le_mul_right r hl
      rw [Nat.succ_mul] at lim ⊢
      obtain ⟨j,hj,hj',p,pp,pd,le⟩ := fail (v+l*r) (by omega) (by omega)
      have sub : small b Y (v+l*r) ⊆ small b Y (v+(l*r+r)) :=
        small_mono h (persist h ones (by omega) (by omega) (by omega))
      have lt : (small b Y (v+l*r)).card < (small b Y (v+(l*r+r))).card := by
        apply card_lt_card
        refine ⟨sub,?_⟩
        intro back
        have ep : p ∈ small b Y (v+(l*r+r)) := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨pp,enters h ones (by omega) (by omega) (by omega) pd,
            ((h.apos _).trans (h.proper _)).ne'⟩,le⟩
        exact fresh h (ones j (by omega) (by omega)) pp pd
          ((Nat.dvd_of_mem_primeFactors (mem_filter.mp (back ep)).1).trans
            (persist h ones (by omega) hj (by omega)))
      have := ih (by omega)
      omega
  exact few'.not_ge (grows K le_rfl)

theorem rich_clean (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+K)
    (hk : 0 < K) (grow : ∀ N H, ∃ j ≥ N, H ≤ a j) (N Y k r : ℕ) (hr : 0 < r) :
    ∃ u ≥ N, (∀ j, u ≤ j → j ≤ u+r → Rich (a j) Y k ∧ (small b Y j).card < K) ∧
      ∀ j, u ≤ j → j < u+r → g j = 1 ∧ a j < a (j+1) ∧
        ∀ p, p.Prime → p ∣ d j → Y < p := by
  obtain ⟨D,pos,cut⟩ := rich_ascent K Y k (K*r) hk (by positivity)
  let M := 3*(a N+D+K+Y^K+1)
  obtain ⟨s,T,ns,st,ls,ht,_,ones⟩ := stretch h (M := M) (n := N)
    (by unfold M; omega) (by unfold M; omega) (grow N M)
  have gap : a s+D+K+Y^K ≤ a T := by unfold M at *; omega
  have hit : ∃ j, s ≤ j ∧ a s+D ≤ a j := ⟨T,st.le,by omega⟩
  let m := Nat.find hit
  have sm : s ≤ m ∧ a s+D ≤ a m := Nat.find_spec hit
  have mt : m ≤ T := Nat.find_min' hit ⟨st.le,by omega⟩
  obtain ⟨v,sv,vm,rich,up⟩ := cut h rise sm.1 sm.2
  have later (j) (hj : v ≤ j) (hj' : j ≤ v+K*r) : (small b Y j).card < K := by
    have prior (i) (hi : s ≤ i) (hi' : i < m) : a i < a s+D :=
      lt_of_not_ge fun e => Nat.find_min hit hi' ⟨hi,e⟩
    have high : a j + Y^K ≤ a T := by
      rcases eq_or_lt_of_le (show s ≤ j by omega) with e|e
      · rw [← e]; omega
      have := prior (j-1) (by omega) (by omega)
      have hu := rise (j-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hu
      omega
    apply few h (show j ≤ T by omega) (fun i _ _ => rise i) high
    intro p hp
    obtain ⟨mem,le⟩ := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors mem,le,fun i hi hi' =>
      (Nat.dvd_of_mem_primeFactors mem).trans (persist h ones (by omega) hi hi')⟩
  obtain ⟨u,vu,uv,clean⟩ := clean_piece (r := r) h (fun j hj hj' => (up j hj hj').1)
    (later (v+K*r) (by omega) le_rfl)
  refine ⟨u,by omega,?_,?_⟩
  · intro j hj hj'
    exact ⟨rich j (by omega) (by omega),later j (by omega) (by omega)⟩
  intro j hj hj'
  obtain ⟨one,gt⟩ := up j (by omega) (by omega)
  exact ⟨one,gt,clean j hj hj'⟩

/-- A test on strictly ascending, prime-rich pieces only. It suffices
to see one small choice prime or K small denominator primes. -/
theorem bounded_of_rich_test {x : ℚ} {s : ℕ} (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (hs : 6 ≤ s) (rise : ∀ j, A x s (j+1) ≤ A x s j+K) (hk : 0 < K)
    (N Y k r : ℕ) (hr : 0 < r)
    (test : ∀ u ≥ N, (∀ j, u ≤ j → j ≤ u+r → Rich (A x s j) Y k) →
      (∀ j, u ≤ j → j < u+r → A x s j < A x s (j+1)) →
      (∃ j, u ≤ j ∧ j ≤ u+r ∧ K ≤ (small (B x s) Y j).card) ∨
      (∃ j, u ≤ j ∧ j < u+r ∧ ∃ p ≤ Y, p.Prime ∧ p ∣ OddProjective.label x s j)) :
    ∃ M, ∀ i, A x s i ≤ M := by
  by_contra hu
  obtain ⟨_,h,_⟩ := upstream_rounded hx ho hs (survives hu)
  obtain ⟨u,nu,rich,clean⟩ := rich_clean h rise hk (growth_of_unbounded hu) N Y k r hr
  rcases test u nu (fun j hj hj' => (rich j hj hj').1) (fun j hj hj' => (clean j hj hj').2.1)
    with ⟨j,hj,hj',big⟩ | ⟨j,hj,hj',p,le,pp,pd⟩
  · exact (rich j hj hj').2.not_ge big
  exact le.not_gt ((clean j hj hj').2.2 p pp pd)

end OddGreedy.Burn
