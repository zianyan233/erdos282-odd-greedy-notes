import Ladder
import Density

/-! Neither bounded-depth residue coverage nor a potential locally constant at
the formal denominator -1 can certify global descent with bounded lookahead. -/
namespace OddGreedy.Descent
open Erdos282

variable {α : Type*}

/-- For each fixed numerator, agreement on all sufficiently large
denominators in some congruence class of -1. -/
def Stable (Ψ : ℕ → ℕ → α) (ρ : ℕ → α) : Prop :=
  ∀ a, 2 ≤ a → ∃ m B : ℕ, 0 < m ∧ ∀ b > B, m ∣ b+1 → Ψ a b = ρ a

theorem Stable.shadow {Ψ : ℕ → ℕ → α} {ρ : ℕ → α} (h : Stable (α := α) Ψ ρ)
    (n a : ℕ) (ha : 2 ≤ a) :
    ∃ m B : ℕ, 0 < m ∧ ∀ {A L b}, Frame A L a b → B < b → m ∣ b+1 →
      a.Coprime b ∧ Ψ a b = ρ a ∧ ∀ t < n,
        ∃ y : ℕ, Odd y ∧ (a+t+1).Coprime y ∧ Ψ (a+t+1) y = ρ (a+t+1) ∧
          greedyUnitFractionRem A ((a : ℚ)/b) t = ((a+t+1 : ℕ) : ℚ)/y := by
  induction n generalizing a with
  | zero =>
    obtain ⟨m,B,hm,hB⟩ := h a ha
    refine ⟨a*m,B,by positivity,?_⟩
    intro A L b _ hb hv
    have h1 := (dvd_mul_right a m).trans hv
    refine ⟨Nat.coprime_of_dvd ?_, hB b hb ((dvd_mul_left m a).trans hv), by simp⟩
    exact fun q hq hqa hqb => hq.not_dvd_one ((Nat.dvd_add_iff_right hqb).mpr (hqa.trans h1))
  | succ n ih =>
    obtain ⟨m,B,hm,hB⟩ := h a ha
    obtain ⟨r,C,hr,hC⟩ := ih (a+1) (by omega)
    refine ⟨2*a*(m*r), max B C, by positivity, ?_⟩
    intro A L b f hb hv
    have h1 : a ∣ b+1 := ((dvd_mul_left a 2).trans (dvd_mul_right _ _)).trans hv
    have hm' : m ∣ b+1 := ((dvd_mul_right m r).trans (dvd_mul_left _ _)).trans hv
    have hr' : r ∣ b+1 := ((dvd_mul_left r m).trans (dvd_mul_left _ _)).trans hv
    refine ⟨Nat.coprime_of_dvd (fun q hq hqa hqb =>
      hq.not_dvd_one ((Nat.dvd_add_iff_right hqb).mpr (hqa.trans h1))), hB b (by omega) hm', ?_⟩
    obtain ⟨k,hk⟩ := hv
    let d := 2*(m*r*k)+1
    have he : b+(a+1) = a*d := by
      calc b+(a+1) = b+1+a := by ring
           _ = a*d := by rw [hk]; dsimp [d]; ring
    have hd : Odd d := ⟨_,rfl⟩
    have hc : C < b*d := lt_of_lt_of_le (by omega : C < b) (Nat.le_mul_of_pos_right b hd.pos)
    have hv' : r ∣ b*d+1 := by
      rw [show b*d+1 = b+1 + r*(2*m*k*b) by dsimp [d]; ring]
      exact dvd_add hr' (dvd_mul_right _ _)
    obtain ⟨fn,h0,_,hs⟩ := f.advance hd he (by omega) (by omega)
    obtain ⟨hco,hv'',ht⟩ := hC fn hc hv'
    intro t htn
    cases t with
    | zero => exact ⟨b*d,fn.odd,hco,hv'',h0⟩
    | succ t =>
      obtain ⟨y,hy,hco',hψ,heq⟩ := ht t (by omega)
      rw [hs, show a+t.succ+1 = a+1+t+1 by omega]
      exact ⟨y,hy,hco',hψ,heq⟩

theorem no_modular_descent {Ψ : ℕ → ℕ → α} {ρ : ℕ → α} (h : Stable Ψ ρ)
    {R : α → α → Prop} (wf : WellFounded R) (A : ℕ) :
    ∃ a ≥ max A 2, ∀ N B : ℕ, ∃ b n : ℕ,
      B < b ∧ 2*a < b ∧ Odd b ∧ a.Coprime b ∧ N < n ∧
      Exact {i | Odd i} a b n ∧ ∀ t < N, ∃ y : ℕ,
        Odd y ∧ (a+t+1).Coprime y ∧
        greedyUnitFractionRem {i | Odd i} ((a : ℚ)/b) t = ((a+t+1 : ℕ) : ℚ)/y ∧
        ¬ R (Ψ (a+t+1) y) (Ψ a b) := by
  let S : Set α := {z | ∃ a ≥ max A 2, ρ a = z}
  obtain ⟨_,⟨a,ha,rfl⟩,hmin⟩ :=
    wf.has_min S ⟨ρ (max A 2),max A 2,le_rfl,rfl⟩
  refine ⟨a,ha,fun N B => ?_⟩
  have ha' : 2 ≤ a := by omega
  obtain ⟨m,C,hm,hc⟩ := h.shadow N a ha'
  obtain ⟨b,n,hb,hs,ho,hco,hv,hn,hf⟩ := unbounded_exact ha' m N (max B C) hm
  obtain ⟨_,h0,ht⟩ := hc (Frame.start (by omega) ho hs) (by omega) hv
  refine ⟨b,n,by omega,hs,ho,hco,hn,hf, fun t htn => ?_⟩
  obtain ⟨y,hy,hcy,hψ,heq⟩ := ht t htn
  refine ⟨y,hy,hcy,heq,?_⟩
  rw [h0,hψ]
  exact hmin _ ⟨a+t+1,by omega,rfl⟩

theorem deep_exceptions (H N B : ℕ) (hH : 0 < H) :
    (∃ b n : ℕ, B < b ∧ H ∣ b+1 ∧ Exceptional2 b ∧ N < n ∧ Exact {i | Odd i} 2 b n) ∧
    (∃ b n : ℕ, B < b ∧ H ∣ b+1 ∧ Exceptional3 b ∧ N < n ∧ Exact {i | Odd i} 3 b n) := by
  constructor
  · obtain ⟨b,n,hb,hs,ho,_,hv,hn,hf⟩ := unbounded_exact (a := 2) (by decide) H (N+22) B hH
    refine ⟨b,n,hb,hv,?_,by omega,hf⟩
    by_contra he
    have ht := (two_termination ho (by omega) he).1 21 le_rfl
    have := (hf 21).mp (by simpa using ht)
    omega
  · obtain ⟨b,n,hb,hs,ho,_,hv,hn,hf⟩ := unbounded_exact (a := 3) (by decide) H (N+21) B hH
    refine ⟨b,n,hb,hv,?_,by omega,hf⟩
    by_contra he
    have ht := (three_termination ho (by omega) he).1 20 le_rfl
    have := (hf 20).mp (by simpa using ht)
    omega

end OddGreedy.Descent
