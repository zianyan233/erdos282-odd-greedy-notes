import BurnRun

/-!
# A persistent prime forces both classes of double rises

An odd multiple of p cannot be reached while p persists. Skipping it
forces two rises of three and puts 3 into the denominator. The class
of the skipped odd multiple determines the class of both rises.
-/

open OddAudit OddSynthesis OddAudit.GeminiLogLog
namespace OddGreedy.Burn

variable {a b d g : ℕ → ℕ} {i n T p r z A₀ : ℕ}

theorem crossing (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3) (m : ℕ) :
    Crossing.Trace a b d g m 3 :=
  ⟨prefixTrace h m, fun j _ => rise j, fun j _ => (h.step j).on',
   fun j _ => (h.step j).odd.1, fun j _ => Four.parity h j⟩

theorem skip (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3) (ho : Odd (a i))
    (big : a i+2 < a (i+2)) :
    a (i+1) = a i+3 ∧ a (i+2) = a i+6 ∧ 3 ∣ b (i+2) ∧ ¬ 3 ∣ a i := by
  have up := rise i
  have up' := rise (i+1)
  change a (i+2) ≤ a (i+1) + 3 at up'
  have hp := Four.parity h i
  have hq : (a (i+1)+a (i+2))%2=1 := Four.parity h (i+1)
  have oh := Nat.odd_iff.mp ho
  have hh (j : ℕ) (hj : i ≤ j) (hlt : j < i+2) : g j = 1 ∧ a j < a (j+1) := by
    have lt : a j < a (j+1) := by
      rcases (show j = i ∨ j = i+1 by omega) with rfl | rfl
      · omega
      change a (i+1) < a (i+2)
      omega
    exact ⟨Four.unit_cost h j (by omega),lt⟩
  have cl := (crossing h rise (i+2)).climb (s := i) (l := 2) le_rfl hh
  rcases cl.equal i le_rfl (by omega) (by omega) with pair|⟨u,v⟩
  · omega
  have dvd := cl.arrive i le_rfl (by omega) u v
  refine ⟨u.symm,by omega,dvd,?_⟩
  intro e
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) e (by omega : 3 ∣ a (i+1))
    (Nat.coprime_mul_iff_right.mp (h.step i).reduced).2

theorem odd_multiple (pp : p.Prime) (lp : 3 < p) (r : ℕ) (hr : r < 3) (A₀ : ℕ) :
    ∃ z, A₀ < z ∧ z ≤ A₀+6*p ∧ Odd z ∧ p ∣ z ∧ z%3 = r := by
  have op := pp.odd_of_ne_two (by omega)
  obtain ⟨x,ox,lo,hi,dv⟩ := odd_crt_ladder (fun _ => p) 1 A₀
    (fun _ _ => op) (fun _ _ => pp.one_lt) (by intros; omega)
  simp only [Finset.prod_const,Finset.card_range,pow_one] at hi
  have dx : p ∣ x := by simpa using dv 0 (by decide)
  have pn : ¬ 3 ∣ p := fun e => (by omega : (3:ℕ) ≠ p)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp e)
  have cover : x%3=r ∨ (x+2*p)%3=r ∨ (x+4*p)%3=r := by
    rw [Nat.add_mod, Nat.add_mod x (4*p), Nat.mul_mod, Nat.mul_mod 4]
    have pn' : p%3 ≠ 0 := mt Nat.dvd_of_mod_eq_zero pn
    clear * - pn' hr
    rcases (show p%3=1 ∨ p%3=2 by omega) with e|e <;>
      rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with f|f|f <;> rw [e,f] <;> omega
  rcases cover with e|e|e
  · exact ⟨x,lo,by omega,Nat.odd_iff.mpr ox,dx,e⟩
  · exact ⟨x+2*p,by omega,by omega,Nat.odd_iff.mpr (by omega),dvd_add dx (dvd_mul_left _ _),e⟩
  exact ⟨x+4*p,by omega,by omega,Nat.odd_iff.mpr (by omega),dvd_add dx (dvd_mul_left _ _),e⟩

/-- A net gain of 6p+6 forces two consecutive rises by three
in either prescribed nonzero residue class. -/
theorem double (h : Trace a b d g) (rise : ∀ j, a (j+1) ≤ a j+3)
    (pp : p.Prime) (lp : 3 < p) (time : n ≤ T)
    (pers : ∀ j, n ≤ j → j ≤ T → p ∣ b j)
    (high : a n + 6*p + 6 ≤ a T) (hr : r = 1 ∨ r = 2) :
    ∃ i, n ≤ i ∧ i+2 ≤ T ∧ Odd (a i) ∧ a i % 3 = r ∧
      a (i+1) = a i+3 ∧ a (i+2) = a i+6 ∧ 3 ∣ b (i+2) := by
  obtain ⟨z,zl,zu,zo,zd,zr⟩ := odd_multiple pp lp (3-r) (by omega) (a n+3)
  have hit : ∃ j, n ≤ j ∧ j ≤ T ∧ Odd (a j) ∧ z ≤ a j := by
    by_cases ot : Odd (a T)
    · exact ⟨T,time,le_rfl,ot,by omega⟩
    have lt : n < T := lt_of_le_of_ne time fun e => by rw [e] at high; omega
    have par := Four.parity h (T-1)
    have up := rise (T-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ T)] at par up
    rw [Nat.odd_iff] at ot
    exact ⟨T-1,by omega,by omega,Nat.odd_iff.mpr (by omega),by omega⟩
  let j := Nat.find hit
  obtain ⟨hj,hjt,oj,big⟩ : n ≤ j ∧ j ≤ T ∧ Odd (a j) ∧ z ≤ a j := Nat.find_spec hit
  have lt : n+2 ≤ j := by
    have := walk (n := n) (fun j _ => rise j) le_rfl hj
    omega
  let i := j-2
  have eq : i+2=j := by unfold i; omega
  have oi : Odd (a i) := by
    have hp := Four.parity h i
    have hq := Four.parity h (i+1)
    rw [show i+1+1 = j from eq] at hq
    have := Nat.odd_iff.mp oj
    exact Nat.odd_iff.mpr (by omega)
  have low : a i < z := lt_of_not_ge fun e => Nat.find_min hit (show i < j by omega)
    ⟨by omega,by omega,oi,e⟩
  have ne : z ≠ a j := fun e => Nat.not_coprime_of_dvd_of_dvd pp.one_lt (e ▸ zd)
    (pers j hj hjt) (h.step j).ab
  have hi := Nat.odd_iff.mp oi
  have hh := Nat.odd_iff.mp oj
  have hz := Nat.odd_iff.mp zo
  obtain ⟨u,v,dv,avoid⟩ := skip h rise oi (by rw [eq]; omega)
  refine ⟨i,by omega,by omega,oi,?_,u,v,dv⟩
  rw [eq] at v
  have choices : z=a i+2 ∨ z=a i+4 := by omega
  have mod : a i%3 ≠ 0 := mt Nat.dvd_of_mod_eq_zero avoid
  clear * - mod choices hr zr
  rcases choices with e|e <;> rw [e,Nat.add_mod] at zr <;>
    rcases (show a i%3=1 ∨ a i%3=2 by omega) with f|f <;> rw [f] at zr <;> omega

end OddGreedy.Burn
