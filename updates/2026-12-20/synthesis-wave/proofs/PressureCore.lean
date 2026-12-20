import FormalConjectures.ErdosProblems.«282»

/-!
# Packing prime divisors between two height bounds

If each successive pair in a finite set has power separation after rescaling
by M, many elements force a large last element. All powers are natural.
-/

open Finset
namespace OddGreedy.Pressure

variable {p q B M C u v r k l m n A z g : ℕ}

private theorem chain {S : Finset ℕ}
    (hM : 0 < M) (base : ∀ p ∈ S, B * M ≤ p)
    (sep : ∀ p ∈ S, ∀ q ∈ S, p < q → p^u ≤ M^r * q^v)
    (he : u = v+r) (hk : k < S.card) :
    ∃ q ∈ S, B^(u^k) * M^(v^k) ≤ q^(v^k) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨p,hp⟩ := card_pos.mp hk
    exact ⟨p,hp,by simpa using base p hp⟩
  | succ k ih =>
    have hn := card_pos.mp (show 0 < S.card by omega)
    let q := S.max' hn
    have hq : q ∈ S := max'_mem _ hn
    have sub := erase_subset q S
    obtain ⟨p,hp,hb⟩ := ih (S := S.erase q) (fun x hx => base x (sub hx))
      (fun x hx y hy => sep x (sub hx) y (sub hy)) (by rw [card_erase_of_mem hq]; omega)
    have hpq : p < q :=
      lt_of_le_of_ne (le_max' _ _ (sub hp)) (mem_erase.mp hp).1
    refine ⟨q,hq,?_⟩
    have h₁ := Nat.pow_le_pow_left hb u
    have h₂ := Nat.pow_le_pow_left (sep p (sub hp) q hq hpq) (v^k)
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h₁
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm u (v^k)] at h₂
    apply le_of_mul_le_mul_right _ (show 0 < M^(r*v^k) by positivity)
    rw [mul_assoc, ← pow_add, pow_succ u, pow_succ v,
      show v^k*v + r*v^k = v^k*u by rw [he]; ring, mul_comm (q ^ _),
      mul_comm (v^k) v]
    exact h₁.trans h₂

/-- A finite count using only a double-exponential height bound and
a separation inequality. The rates m and l need not be coprime. -/
theorem pack {S : Finset ℕ} (hM : 0 < M) (hB : 1 < B) (hv : 0 < v)
    (base : ∀ p ∈ S, B * M ≤ p)
    (height : ∀ p ∈ S, p < B^(2^n))
    (sep : ∀ p ∈ S, ∀ q ∈ S, p < q → p^u ≤ M^r * q^v)
    (he : u = v+r) (rate : 2^l * v^m ≤ u^m) (hn : n ≤ l*k) :
    S.card ≤ m*k := by
  by_contra! h
  obtain ⟨q,hq,hb⟩ := chain hM base sep he h
  have hw := Nat.pow_le_pow_left rate k
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hw
  have hpow : 2^n * v^(m*k) ≤ u^(m*k) :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hn)).trans hw
  have hh := Nat.pow_lt_pow_left (height q hq) (show v^(m*k) ≠ 0 by positivity)
  rw [← pow_mul] at hh
  exact (hh.trans_le ((Nat.pow_le_pow_right (by omega : 0 < B) hpow).trans
    ((Nat.le_mul_of_pos_right _ (by positivity : 0 < M^(v^(m*k)))).trans hb))).false

/-- A first loss before 4pq with a large cancellation is expensive.
Either it crosses the proposed power threshold or the pair is separated. -/
theorem separate (ha : 0 < A)
    (price : p^2 ≤ g) (top : A < 4*p*q) (gap : g*z < 2*A)
    (scale : C * 2^(v+r) * 4^v ≤ M^(2*r))
    (floor : A^r ≤ C*z^(v+r)) :
    p^(v+2*r) ≤ M^(2*r)*q^v := by
  have hp : 0 < p := by by_contra! he; rw [show p = 0 by omega] at top; simp at top
  have h₁ : p^(2*(v+r)) * z^(v+r) ≤ (2*A)^(v+r) := by
    rw [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left ((Nat.mul_le_mul_right z price).trans gap.le) _
  have h₂ : p^(2*(v+r)) * A^r ≤ C * 2^(v+r)*A^v * A^r := by
    calc
      _ ≤ p^(2*(v+r)) * (C*z^(v+r)) := Nat.mul_le_mul_left _ floor
      _ = C * (p^(2*(v+r)) * z^(v+r)) := by ring
      _ ≤ C * (2*A)^(v+r) := Nat.mul_le_mul_left _ h₁
      _ = _ := by rw [mul_pow, pow_add A]; ring
  have h₃ := le_of_mul_le_mul_right h₂ (by positivity : 0 < A^r)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < p^v)
  calc
    _ = p^(2*(v+r)) := by rw [← pow_add]; congr 1; omega
    _ ≤ C * 2^(v+r)*A^v := h₃
    _ ≤ C * 2^(v+r)*(4*p*q)^v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left top.le _)
    _ = C * 2^(v+r) * 4^v * q^v * p^v := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ scale)

/-- In the range r/(v+r) ≤ 1/2, a violation of separation
makes the cancellation smaller than the fourth power of either prime. -/
theorem unique_size (hp : 0 < p) (hr : r ≤ v)
    (scale : 4^v ≤ M^(2*r)) (bad : M^(2*r)*q^v < p^(v+2*r)) :
    4*p*q < p^4 := by
  have h : (4*q)^v < (p^3)^v := by
    rw [mul_pow, ← pow_mul]
    exact ((Nat.mul_le_mul_right _ scale).trans_lt bad).trans_le
      (Nat.pow_le_pow_right hp (by omega))
  have h' : 4*q < p^3 := lt_of_not_ge (fun hn => h.not_ge (Nat.pow_le_pow_left hn _))
  rw [show 4*p*q=p*(4*q) by ring, show p^4=p*p^3 by ring]
  exact Nat.mul_lt_mul_of_pos_left h' hp

/-- A cancellation pays at most one prime with this size test. -/
theorem unique_charge (hp : p.Prime) (hq : q.Prime) (hg : 0 < g)
    (h₁ : p^2 ∣ g) (h₂ : q^2 ∣ g) (h₃ : g < p^4) (h₄ : g < q^4) :
    p = q := by
  by_contra ne
  have hc := (Nat.coprime_primes hp hq).mpr ne
  have hh := Nat.le_of_dvd hg (((hc.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd h₁ h₂)
  rcases le_total p q with h|h
  · have hl : p^4 ≤ p^2*q^2 := by
      rw [show p^4=p^2*p^2 by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
    exact h₃.not_ge (hl.trans hh)
  · have hl : q^4 ≤ p^2*q^2 := by
      rw [show q^4=q^2*q^2 by ring]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
    exact h₄.not_ge (hl.trans hh)

#print axioms pack
#print axioms separate
#print axioms unique_size
#print axioms unique_charge
end OddGreedy.Pressure
