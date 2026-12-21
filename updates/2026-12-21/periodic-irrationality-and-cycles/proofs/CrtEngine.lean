import Probe

/-! # Kernel verification of finite CRT exclusions -/

namespace OddGreedy.PowerTest.Returns
open Wide Sieve
set_option maxHeartbeats 1300000
variable {r p : ℕ} {b : ℕ → ℕ}

def cover (r m : ℕ) (s : List ℕ) := ∀ b, Chain (cycle r) b → b 0%m ∈ s

lemma seed (r : ℕ) : cover r 1 [0] := fun b _ => by simp [Nat.mod_one]

lemma refine_cover (hr : r < 3) (hp : p.Prime) (hd : p ∣ modulus r)
    {m : ℕ} (hm : 0 < m) {s : List ℕ} (hs : cover r m s) (n : ℕ) (z : List ℕ)
    (hc : liftCheck r p m n s (fun y => z.contains y) = true) :
    cover r (m*p) z := by
  intro b h
  exact List.contains_iff_mem.mp (lift_ok hr h hp hd hm (hs b h) hc)

def crt (m n u v a b : ℕ) := (u*a+v*b)%(m*n)
def merge (m n u v : ℕ) (s z : List ℕ) :=
  s.flatMap (fun x => z.map (fun y => crt m n u v x y))

lemma merged {m n : ℕ} {s z : List ℕ} (hs : cover r m s) (hz : cover r n z)
    (u v : ℕ) (hc : m.Coprime n ∧ u ≡ 1 [MOD m] ∧ v ≡ 0 [MOD m] ∧
      u ≡ 0 [MOD n] ∧ v ≡ 1 [MOD n]) :
    cover r (m*n) (merge m n u v s z) := by
  intro b h
  obtain ⟨hm,hu,hv,hu',hv'⟩ := hc
  apply List.mem_flatMap.mpr
  refine ⟨_,hs b h,List.mem_map.mpr ⟨_,hz b h,?_⟩⟩
  change u*(b 0%m)+v*(b 0%n) ≡ b 0 [MOD m*n]
  apply (Nat.modEq_and_modEq_iff_modEq_mul hm).mp
  exact ⟨by simpa using (hu.mul (Nat.mod_modEq (b 0) m)).add (hv.mul_right (b 0%n)),
    by simpa using (hu'.mul_right (b 0%m)).add (hv'.mul (Nat.mod_modEq (b 0) n))⟩

def replayPrime (r : ℕ) := if r = 0 then 13 else 29

def replay (r x : ℕ) :=
  let p := replayPrime r
  probe r p 0 (p^14) (x%(p^14)) 112

lemma replay_ok (hr : r < 3) (h : Chain (cycle r) b) : replay r (b 0) = true := by
  have hp : (replayPrime r).Prime ∧ replayPrime r ∣ modulus r := by
    interval_cases r <;> decide +kernel
  exact probe_ok hr h hp.1 hp.2 0 0 _ _

def screen (r _m limit : ℕ) (s : List ℕ) := s.all fun x => decide (limit ≤ x) || !replay r x

theorem excluded (hr : r < 3) {m : ℕ} {s : List ℕ} (hs : cover r m s)
    (L : ℕ) (hl : L ≤ m) (hc : screen r m L s = true) (h : Chain (cycle r) b) : L ≤ b 0 := by
  by_contra! he
  have hh := List.all_eq_true.mp hc _ (hs b h)
  simp [Nat.mod_eq_of_lt (he.trans_le hl),he.not_ge,replay_ok hr h] at hh

lemma parameter_lower (hr : r < 3) {t : ℝ} (ht : Test (cycle r) t) {L : ℕ}
    (hb : L ≤ witness (cycle r) t 0) :
    2*(L:ℝ) + cycle r 1 - 1 ≤ t := by
  have hh := (abs_le.mp ((test_data (properties _ hr).1 ht).center 0)).1
  rw [wave_zero] at hh
  have hl : (L:ℝ) ≤ witness (cycle r) t 0 := by exact_mod_cast hb
  linarith

end OddGreedy.PowerTest.Returns
