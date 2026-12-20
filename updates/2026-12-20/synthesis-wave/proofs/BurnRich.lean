import BurnThree
import RichRuns

/-!
# Placing a rich interval inside any sufficiently large gain

The certificate from rich_interval can be translated by a fixed period.
A last exit and a first entry isolate a stretch of entirely rich vertices
inside the prescribed part of the trajectory. A smaller interval of
strictly positive jumps follows from the reciprocity crossing theorem.
-/

open Finset OddAudit OddSynthesis
namespace OddGreedy.Burn

variable {a b d g : ℕ → ℕ} {n l m t K k r Y : ℕ}

def Rich (x Y k : ℕ) : Prop := k ≤ (x.primeFactors.filter (Y ≤ ·)).card

theorem rich_of_many {x : ℕ} (hk : k+Y ≤ x.primeFactors.card) : Rich x Y k := by
  have sub : x.primeFactors ⊆ range Y ∪ x.primeFactors.filter (Y ≤ ·) := by
    intro p hp
    rcases lt_or_ge p Y with h|h
    · exact mem_union.mpr (.inl (mem_range.mpr h))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨hp,h⟩))
  have := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at this
  unfold Rich
  omega

theorem periodic_rich (Y k W : ℕ) :
    ∃ D, ∀ A : ℕ, ∃ z, A < z ∧ z ≤ A+D ∧ ∀ x, z ≤ x → x < z+W → Rich x Y k := by
  obtain ⟨m,hm,rich⟩ := rich_interval (k+Y) W 0
  let P := ∏ j ∈ range W, (m+j)
  have pos : 0 < P := prod_pos fun j _ => by omega
  refine ⟨m+P,?_⟩
  intro A
  let z := m+P*(A/P+1)
  have eq : z = m+P*(A/P)+P := by unfold z; rw [Nat.mul_succ,add_assoc]
  have := Nat.mod_add_div A P
  have := Nat.mod_lt A pos
  refine ⟨z,by omega,by omega,?_⟩
  intro x lo hi
  have dvd : m+(x-z) ∣ P := dvd_prod_of_mem (fun j => m+j) (mem_range.mpr (by omega))
  have mx : m+(x-z) ∣ x := by
    have e : x = (m+(x-z))+P*(A/P+1) := by unfold z at *; omega
    calc
      m+(x-z) ∣ (m+(x-z))+P*(A/P+1) := dvd_add (dvd_refl _) (dvd_mul_of_dvd_left dvd _)
      _ = x := e.symm
  apply rich_of_many
  apply (rich (x-z) (by omega)).trans
  apply card_le_card
  intro p hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
    (Nat.dvd_of_mem_primeFactors hp).trans mx,by omega⟩

theorem segment (K Y k L : ℕ) :
    ∃ D > 0, ∀ {a : ℕ → ℕ} {l m}, (∀ i, a (i+1) ≤ a i+K) → l ≤ m → a l+D ≤ a m →
      ∃ u t, l ≤ u ∧ u ≤ t ∧ t ≤ m ∧ a u+L ≤ a t ∧
        ∀ j, u ≤ j → j ≤ t → Rich (a j) Y k := by
  obtain ⟨P,all⟩ := periodic_rich Y k (L+2*K+1)
  refine ⟨P+K+L+1,by omega,?_⟩
  intro a l m rise lm gain
  obtain ⟨z,zl,zu,rich⟩ := all (a l)
  have hit : ∃ t, l ≤ t ∧ z+K+L ≤ a t := ⟨m,lm,by omega⟩
  let t := Nat.find hit
  have ht : l ≤ t ∧ z+K+L ≤ a t := Nat.find_spec hit
  have tm : t ≤ m := Nat.find_min' hit ⟨lm,by omega⟩
  have prior (j) (hj : l ≤ j) (e : j < t) : a j < z+K+L :=
    lt_of_not_ge fun he => Nat.find_min hit e ⟨hj,he⟩
  let S := (Icc l t).filter fun j => a j < z
  have ne : S.Nonempty := ⟨l,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,ht.1⟩,zl⟩⟩
  let v := S.max' ne
  have hv : v ∈ S := S.max'_mem ne
  obtain ⟨iv,small⟩ := mem_filter.mp hv
  obtain ⟨lv,vt⟩ := mem_Icc.mp iv
  have lt : v < t := lt_of_le_of_ne vt fun e => by rw [e] at small; omega
  have := rise v
  refine ⟨v+1,t,by omega,lt,tm,by omega,?_⟩
  intro j hj jt
  apply rich
  · by_contra! he
    have : j ≤ v := le_max' S j (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,jt⟩,he⟩)
    omega
  have := rise (j-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at this
  have := prior (j-1) (by omega) (by omega)
  omega

theorem shifted (h : Trace a b d g) (rise : ∀ i, a (i+1) ≤ a i+K) (u t : ℕ) :
    Crossing.Trace (fun j => a (u+j)) (fun j => b (u+j)) (fun j => d (u+j))
      (fun j => g (u+j)) t K := by
  have tr : Trace (fun j => a (u+j)) (fun j => b (u+j)) (fun j => d (u+j)) (fun j => g (u+j)) :=
    ⟨fun j => h.two _,fun j => h.proper _,fun j => h.step _⟩
  exact ⟨prefixTrace tr t,fun j _ => rise (u+j),fun j _ => (tr.step j).on',
    fun j _ => (tr.step j).odd.1,fun j _ => Four.parity tr j⟩

/-- Uniform in the trajectory and the starting index. -/
theorem rich_ascent (K Y k r : ℕ) (hk : 0 < K) (hr : 0 < r) :
    ∃ D > 0, ∀ {a b d g : ℕ → ℕ} {l m}, Trace a b d g → (∀ i, a (i+1) ≤ a i+K) →
      l ≤ m → a l+D ≤ a m →
      ∃ v, l ≤ v ∧ v+r ≤ m ∧ (∀ j, v ≤ j → j ≤ v+r → Rich (a j) Y k) ∧
        ∀ j, v ≤ j → j < v+r → g j = 1 ∧ a j < a (j+1) := by
  obtain ⟨D,pos,big⟩ := segment K Y k (4*Crossing.period (r*K))
  refine ⟨D,pos,?_⟩
  intro a b d g l m h rise lm high
  obtain ⟨u,t,lu,ut,tm,jump,rich⟩ := big rise lm high
  have block := shifted h rise u (t-u)
  obtain ⟨s,limit,up⟩ := block.positive_window hr hk
    (by simp only [Nat.add_zero,Nat.add_sub_of_le ut]; exact jump)
  refine ⟨u+s,by omega,by omega,fun j hj hj' => rich j (by omega) (by omega),?_⟩
  intro j hj hj'
  have ej := up (j-u) (by omega) (by omega)
  simpa only [← Nat.add_assoc,Nat.add_sub_of_le (show u ≤ j by omega)] using ej

end OddGreedy.Burn
