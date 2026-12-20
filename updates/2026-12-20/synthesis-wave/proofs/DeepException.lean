import DeepScales

/-!
# Counting distinct exceptions to the size bound

The threshold uses the maximum at the end of the interval. Each
exception has a first erasure after the cut, possibly simultaneous.
-/

open Finset OddAudit
namespace OddGreedy.Deep
variable {a b : ℕ → ℕ} {p q w u k D v n T C Z x y : ℕ}

noncomputable def exceptional (a b : ℕ → ℕ) (n T w q C Z : ℕ) :=
  (leaks b n T).filter (fun y => Z ≤ y ∧ w*ll (peak a T)+C < q*ll y)

theorem erasure (mem : y ∈ exceptional a b n T w q C Z) :
    y ∈ (b n).primeFactors ∧ Z ≤ y ∧ w*ll (peak a T)+C < q*ll y ∧
    ∃ i, n ≤ i ∧ i < T ∧ (∀ j, n ≤ j → j ≤ i → y ∣ b j) ∧ ¬ y ∣ b (i+1) := by
  classical
  obtain ⟨hm,le,price⟩ := mem_filter.mp mem
  obtain ⟨hp,j,nj,jt,no⟩ := mem_filter.mp hm
  refine ⟨hp,le,price,?_⟩
  have hit : ∃ i, n ≤ i ∧ ¬ y ∣ b i := ⟨j,nj,no⟩
  let m := Nat.find hit
  have miss : n ≤ m ∧ ¬ y ∣ b m := Nat.find_spec hit
  have mj : m ≤ j := Nat.find_min' hit ⟨nj,no⟩
  have nm : n < m := lt_of_le_of_ne miss.1 (by
    intro eq
    exact miss.2 (eq ▸ Nat.dvd_of_mem_primeFactors hp))
  refine ⟨m-1,by omega,by omega,?_,by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact miss.2⟩
  intro i ni im
  exact of_not_not fun out => Nat.find_min hit (by change i < m; omega) ⟨ni,out⟩

def reserve (q D v C : ℕ) := C*v+2*D*C+2*q*D*v+C

set_option maxHeartbeats 600000 in
theorem after_deletion (hv : 0 < v)
    (cap : (p*v+2*u*D)*x+reserve q D v C ≤ q*(2*(k*D)))
    {S W : Finset ℕ} (card : S.card = k) (count : q*W.card ≤ u*x+C) :
    p*x+C ≤ q*(2*(((S \ W).card/v)*D)) := by
  have rem : k ≤ (S \ W).card/v*v + v + W.card := by
    have le : S.card ≤ (S \ W).card+W.card := card_le_card_sdiff_add_card
    have := Nat.div_add_mod (S \ W).card v
    have := Nat.mod_lt (S \ W).card hv
    rw [mul_comm (_/v)]
    omega
  have room := Nat.mul_le_mul_left (2*q*D) rem
  have paid := Nat.mul_le_mul_left (2*D) count
  apply Nat.le_of_mul_le_mul_right _ hv
  unfold reserve at cap
  linarith only [cap,room,paid,Nat.zero_le C]

end OddGreedy.Deep
