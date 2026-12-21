import Counting
import Masks

/-! Direct termination and the exact sizes of the certified congruence classes. -/
namespace OddGreedy.Descent
open Erdos282 DirectSlices Filter Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def M₂ : ℕ := 1172408805067500
def M₃ : ℕ := 586204402533750

theorem two_count (k : ℕ) :
    ((range (M₂*k)).filter Exceptional2).card = 154297664000*k :=
  count_three_boxes (s := box2_0) (t := box2_1) (u := box2_2) (m := M₂)
    (k₁ := 13) (k₂ := 3289) (k₃ := 168245) (by decide +kernel) k

theorem three_count (k : ℕ) :
    ((range (M₃*k)).filter Exceptional3).card = 80125704960*k :=
  count_three_boxes (s := box3_0) (t := box3_1) (u := box3_2) (m := M₃)
    (k₁ := 13) (k₂ := 3289) (k₃ := 168245) (by decide +kernel) k

theorem two_periodic (b : ℕ) : Exceptional2 (b%M₂) ↔ Exceptional2 b := by
  have h := Nat.mod_modEq b M₂
  unfold Exceptional2
  rw [inside_congr box2_0 (h.of_dvd (by decide +kernel)),
    inside_congr box2_1 (h.of_dvd (by decide +kernel)),
    inside_congr box2_2 (h.of_dvd (by decide +kernel))]

theorem three_periodic (b : ℕ) : Exceptional3 (b%M₃) ↔ Exceptional3 b := by
  have h := Nat.mod_modEq b M₃
  unfold Exceptional3
  rw [inside_congr box3_0 (h.of_dvd (by decide +kernel)),
    inside_congr box3_1 (h.of_dvd (by decide +kernel)),
    inside_congr box3_2 (h.of_dvd (by decide +kernel))]

theorem two_domain {b} (h : Exceptional2 b) : Odd b := by
  rw [Nat.odd_iff]
  have hb : b%4 ∈ ([3] : List ℕ) := by
    rcases h with h|h|h <;> exact h.1
  rw [List.mem_singleton] at hb
  omega

theorem three_domain {b} (h : Exceptional3 b) : Odd b ∧ b%3 ≠ 0 := by
  have hb : b%2 ∈ ([1] : List ℕ) ∧ b%9 ∈ ([8] : List ℕ) := by
    rcases h with h|h|h <;> exact ⟨h.1,h.2.1⟩
  simp only [List.mem_singleton] at hb
  rw [Nat.odd_iff]
  omega

theorem count_complement {D E : ℕ → Prop} [DecidablePred D] [DecidablePred E]
    (sub : ∀ {b}, E b → D b) (n : ℕ) :
    ((range n).filter fun b => D b ∧ ¬E b).card =
      ((range n).filter D).card - ((range n).filter E).card := by
  have he : ((range n).filter fun b => D b ∧ ¬E b) =
      (range n).filter D \ (range n).filter E := by
    ext b
    rw [Finset.mem_sdiff]
    simp only [Finset.mem_filter]
    tauto
  rw [he, card_sdiff_of_subset]
  intro b h
  exact mem_filter.mpr ⟨(mem_filter.mp h).1, sub (mem_filter.mp h).2⟩

theorem odds_card (k : ℕ) : ((range (2*k)).filter Odd).card = k := by
  have he : (range (2*k)).filter Odd =
      (range (2*k)).filter fun b => Inside b [(2,[1])] := by
    ext b
    rw [mem_filter, mem_filter, Inside, Inside, and_true, List.mem_singleton, Nat.odd_iff]
  rw [he]
  exact count_mul (s := [(2,[1])]) (by decide) k |>.trans (one_mul k)

theorem two_covered (k : ℕ) :
    ((range (M₂*k)).filter fun b => Odd b ∧ ¬Exceptional2 b).card = 586050104869750*k := by
  rw [count_complement two_domain, two_count]
  have he : M₂*k = 2*(586204402533750*k) := by rw [← mul_assoc]; rfl
  rw [he, odds_card]
  omega

theorem three_covered (k : ℕ) :
    ((range (M₃*k)).filter fun b => Odd b ∧ ¬Exceptional3 b).card = 293022075561915*k := by
  rw [count_complement (E := Exceptional3) (D := Odd) (fun h => (three_domain h).1), three_count]
  have he : M₃*k = 2*(293102201266875*k) := by rw [← mul_assoc]; rfl
  rw [he, odds_card]
  omega

theorem three_reduced_covered (k : ℕ) :
    ((range (M₃*k)).filter fun b => (Odd b ∧ b%3 ≠ 0) ∧ ¬Exceptional3 b).card =
      195321341806290*k := by
  rw [count_complement three_domain, three_count]
  have he : ((range (M₃*k)).filter fun b => Odd b ∧ b%3 ≠ 0) =
      (range (M₃*k)).filter fun b => Inside b [(6,[1,5])] := by
    ext b
    rw [mem_filter, mem_filter, Inside, Inside, and_true, Nat.odd_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rw [← Nat.mod_mod_of_dvd b (by decide : 2 ∣ 6), ← Nat.mod_mod_of_dvd b (by decide : 3 ∣ 6)]
    have hmod : b % 6 < 6 := Nat.mod_lt b (by decide)
    generalize b % 6 = i at *
    interval_cases i <;> norm_num
  rw [he, show M₃*k = period [(6,[1,5])] * (97700733755625*k) by rw [← mul_assoc]; rfl,
    count_mul (by decide), show volume [(6,[1,5])] = 2 by rfl]
  omega

theorem two_termination {b : ℕ} (hb : Odd b) (h : 2 < b) (hc : ¬ Exceptional2 b) :
    (∀ t ≥ 21, greedyUnitFractionRem {n | Odd n} ((2 : ℚ)/b) t = 0) ∧
    greedyUnitFractionRem {n | Odd n} ((2 : ℚ)/b) =ᶠ[atTop] 0 := by
  suffices ht : ∀ t ≥ 21, greedyUnitFractionRem {n | Odd n} ((2 : ℚ)/b) t = 0 from
    ⟨ht, eventually_atTop.mpr ⟨21, ht⟩⟩
  intro t ht
  by_cases e : b = 3
  · subst b
    exact erdos_282_two_thirds.2.2.2.1 t (by omega)
  have := Nat.odd_iff.mp hb
  have f := Frame.start (a := 2) (by decide) hb (by omega)
  by_contra hn
  apply hc
  apply sieve2 hb
  exact f.survives (t := t) (by omega) (by simpa using hn)

theorem three_termination {b : ℕ} (hb : Odd b) (h : 3 < b) (hc : ¬ Exceptional3 b) :
    (∀ t ≥ 20, greedyUnitFractionRem {n | Odd n} ((3 : ℚ)/b) t = 0) ∧
    greedyUnitFractionRem {n | Odd n} ((3 : ℚ)/b) =ᶠ[atTop] 0 := by
  suffices ht : ∀ t ≥ 20, greedyUnitFractionRem {n | Odd n} ((3 : ℚ)/b) t = 0 from
    ⟨ht, eventually_atTop.mpr ⟨20, ht⟩⟩
  intro t ht
  by_cases e : b = 5
  · subst b
    exact (erdos_282_three_div_reduced_slice hb (by decide) (by decide)).2.1 t (by omega)
  have := Nat.odd_iff.mp hb
  have f := Frame.start (a := 3) (by decide) hb (by omega)
  by_contra hn
  apply hc
  apply sieve3 hb
  exact f.survives (t := t) (by omega) (by simpa using hn)

end OddGreedy.Descent
