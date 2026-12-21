import Jets

/-!
# The derivative denominator, including the exceptional local factors

For c = Aᵢ₊₁ write 2x+c = δ(c) u. The retained primes on this row
are the regular odd primes, the primes of c/δ(c), and 2 if c is odd.
The other factors of the period denominator are allowed to ramify here.
The correction uses only the observed slopes and fixed word data.
-/
namespace OddGreedy.PowerTest.Jets
open Box42 Returns Finset
noncomputable section
set_option maxHeartbeats 2000000

def dyad (c : ℕ) := if c%2 = 0 then 2 else 1
def coeff (c : ℕ) := if c%2 = 0 then 1 else 2
def half (c : ℕ) := c / dyad c
def rate (r : ℕ) := leading r 8 / 16
def guard (r c : ℕ) := base r * (coeff c * half c)
def mask (r c : ℕ) := rate r / Nat.gcd (rate r) (guard r c ^ 16)
def localSlope (r : ℕ) (b : ℕ → ℕ) (i : ℕ) :=
  coeff (cycle r (i+1)) * b i + half (cycle r (i+1))

/-- The full part of u supported on primes of m. -/
def part (u m : ℕ) := u.gcd (m^u)
def removed (r : ℕ) (b : ℕ → ℕ) (i : ℕ) :=
  part (localSlope r b i) (mask r (cycle r (i+1)))
def kept (r : ℕ) (b : ℕ → ℕ) (i : ℕ) := localSlope r b i / removed r b i
def loss (r : ℕ) (b : ℕ → ℕ) (j : ℕ) := ∏ i ∈ range (8*j), removed r b i
def residue (r : ℕ) (b : ℕ → ℕ) (j : ℕ) := ∏ i ∈ range (8*j), kept r b i

variable {r z : ℕ} {b : ℕ → ℕ}

lemma split_c (c : ℕ) : dyad c * half c = c ∧ dyad c * coeff c = 2 ∧
    (coeff c).Coprime (half c) := by
  unfold half dyad coeff
  split
  · exact ⟨by omega,rfl,Nat.coprime_one_left _⟩
  · exact ⟨by omega,rfl,Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))⟩

lemma slope_eq (r : ℕ) (b : ℕ → ℕ) (i : ℕ) :
    slope r b i = dyad (cycle r (i+1)) * localSlope r b i := by
  rw [slope,localSlope,mul_add,← mul_assoc,(split_c _).1,(split_c _).2.1]

lemma slope_pos (hr : r < 5) (b : ℕ → ℕ) (i : ℕ) : 0 < localSlope r b i :=
  Nat.pos_of_dvd_of_pos (by rw [slope_eq]; exact dvd_mul_left _ _)
    (show 0 < slope r b i from Nat.add_pos_right _ ((properties r hr).1.pos _))

lemma rate_pos (hr : r < 5) : 0 < rate r := by interval_cases r <;> decide +kernel

lemma mask_data (hr : r < 5) (i : ℕ) :
    let c := cycle r i
    (mask r c).Coprime (guard r c) ∧ guard r c ∣ rate r ^ 4 ∧
    rate r ∣ mask r c * guard r c ^ 16 := by
  have ht : ∀ r : Fin 5, ∀ k : Fin 8,
      let c := cycle r k
      (mask r c).Coprime (guard r c) ∧ guard r c ∣ rate r ^ 4 ∧
      rate r ∣ mask r c * guard r c ^ 16 := by decide +kernel
  have he := ht ⟨r,hr⟩ ⟨i%8,by omega⟩
  dsimp only at he
  rwa [Box42.mod_eight] at he

lemma no_mask (i : ℕ) : mask 0 (cycle 0 i) = 1 := by
  have ht : ∀ k : Fin 8, mask 0 (cycle 0 k) = 1 := by decide +kernel
  rw [← Box42.mod_eight]
  exact ht ⟨_,by omega⟩

lemma removed_dvd (r : ℕ) (b : ℕ → ℕ) (i : ℕ) : removed r b i ∣ localSlope r b i :=
  Nat.gcd_dvd_left _ _

lemma remove_mul (r : ℕ) (b : ℕ → ℕ) (i : ℕ) :
    removed r b i * kept r b i = localSlope r b i := Nat.mul_div_cancel' (removed_dvd r b i)

lemma clean_part {u m : ℕ} (hu : 0 < u) : (u / part u m).Coprime m := by
  let g := part u m
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have hd : g ∣ m^u := Nat.gcd_dvd_right _ _
  have hc : (u/g).Coprime (m^u/g) := Nat.coprime_div_gcd_div_gcd hg
  apply Nat.coprime_of_dvd'
  intro p hp h₁ h₂
  have hh := ((hc.of_dvd_left h₁).pow_left u).dvd_of_dvd_mul_right
    (show p^u ∣ g*(m^u/g) by rw [Nat.mul_div_cancel' hd]; exact pow_dvd_pow_of_dvd h₂ _)
  have hl := (Nat.le_of_dvd hg hh).trans (Nat.le_of_dvd hu (Nat.gcd_dvd_left u (m^u)))
  exact (not_le.mpr ((Nat.lt_two_pow_self (n := u)).trans_le (Nat.pow_le_pow_left hp.two_le _)) hl).elim

lemma kept_iff (hr : r < 5) (b : ℕ → ℕ) (i : ℕ) :
    (kept r b i).Coprime (rate r) ↔
      (localSlope r b i).Coprime (base r) ∧ (b i).Coprime (half (cycle r (i+1))) := by
  let c := cycle r (i+1)
  obtain ⟨hm,hg,hd⟩ := mask_data hr (i+1)
  have he : (localSlope r b i).Coprime (guard r c) ↔
      (localSlope r b i).Coprime (base r) ∧ (b i).Coprime (half c) := by
    have hf := (split_c c).2.2
    change (coeff c * b i + half c).Coprime (base r * (coeff c * half c)) ↔
      (coeff c * b i + half c).Coprime (base r) ∧ _
    rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right,Nat.coprime_mul_left_add_left,
      Nat.coprime_add_self_left,Nat.coprime_mul_iff_left]
    exact ⟨fun h => ⟨h.1,h.2.2.2⟩,fun h => ⟨h.1,hf.symm,hf,h.2⟩⟩
  rw [← he]
  constructor
  · intro hc
    rw [← remove_mul]
    exact ((hm.pow_left _).of_dvd_left (Nat.gcd_dvd_right _ _)).mul_left
      ((hc.pow_right 4).of_dvd_right hg)
  · intro hc
    have hk := hc.of_dvd_left (show kept r b i ∣ localSlope r b i by
      rw [← remove_mul]; exact dvd_mul_left _ _)
    exact ((clean_part (m := mask r c) (slope_pos hr b i)).mul_right (hk.pow_right 16)).of_dvd_right hd

lemma regular_unit (hr : r < 5) (h : Path (cycle r) b) (n : ℕ) :
    (firstNum r b n).Coprime (base r) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro i _
  apply cop_prod
  intro p hp
  obtain ⟨k,j,hk,rfl⟩ : ∃ k j, k < 8 ∧ i = 8*j+k := ⟨i%8,i/8,by omega,by omega⟩
  obtain ⟨hp',hc⟩ := pathRegular hr h j k hk hp
  rw [slope,Nat.add_assoc,Box42.phase]
  exact (hp'.coprime_iff_not_dvd.mpr hc).symm

lemma kept_unit (hr : r < 5) (h : Path (cycle r) b) (i : ℕ) :
    (kept r b i).Coprime (rate r) := by
  rw [kept_iff hr]
  have ht := Nat.coprime_prod_left_iff.mp (regular_unit hr h (i+1)) i (mem_range.mpr (by omega))
  rw [slope_eq] at ht
  exact ⟨(Nat.coprime_mul_iff_left.mp ht).2, (pathUnit hr h i).of_dvd_right
    ((show half (cycle r (i+1)) ∣ cycle r (i+1) from ⟨_,by rw [mul_comm,(split_c _).1]⟩).trans
      (letter_dvd hr _))⟩

lemma period_product (f : ℕ → ℕ) (r j : ℕ) :
    (∏ i ∈ range (8*j), f (cycle r i)) = (∏ i ∈ range 8, f (cycle r i))^j := by
  induction j with
  | zero => simp
  | succ j ih => simp only [Nat.mul_succ,prod_range_add,Box42.phase,ih,pow_succ]

lemma leading_prod (r n : ℕ) : leading r n = ∏ i ∈ range n, cycle r i := by
  induction n with
  | zero => simp [leading]
  | succ n ih => rw [leading,ih,prod_range_succ]

lemma period_data (hr : r < 5) (j : ℕ) :
    leading r (8*j) = 16^j * rate r^j ∧
    (∏ i ∈ range (8*j), dyad (cycle r (i+1))) = 16^j := by
  constructor
  · have h := period_product id r j
    simp only [id_eq,← leading_prod] at h
    rw [h,← mul_pow,show leading r 8 = 16*rate r by interval_cases r <;> decide +kernel]
  · have ht : (∏ i ∈ range 8, dyad (cycle r (i+1))) = 16 := by interval_cases r <;> decide +kernel
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,prod_range_add,ih,pow_succ,← ht]
      simp only [Nat.add_assoc,Box42.phase]

lemma loss_pos (hr : r < 5) (b : ℕ → ℕ) (j : ℕ) : 0 < loss r b j :=
  prod_pos fun i _ => Nat.gcd_pos_of_pos_left _ (slope_pos hr b i)

lemma factored (hr : r < 5) (he : ∀ n, value r n z = (b n : ℚ)) (j : ℕ) :
    tangent r (8*j) z = ((loss r b j : ℚ) * residue r b j) / ↑(rate r ^ j) := by
  have hf : firstNum r b (8*j) = 16^j * (loss r b j * residue r b j) := by
    unfold firstNum loss residue
    rw [← (period_data hr j).2,← prod_mul_distrib,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [remove_mul,slope_eq]
  rw [(fractions hr he _).1,hf,(period_data hr j).1]
  push_cast
  field_simp

theorem adjusted_iff (hr : r < 5) (he : ∀ n, value r n z = (b n : ℚ)) {j : ℕ} (hj : 0 < j) :
    (tangent r (8*j) z / loss r b j).den = rate r ^ j ↔
      ∀ i < 8*j, (kept r b i).Coprime (rate r) := by
  have hp : (loss r b j : ℚ) ≠ 0 := by exact_mod_cast (loss_pos hr b j).ne'
  have hh : tangent r (8*j) z / loss r b j = (residue r b j : ℚ) / ↑(rate r ^ j) := by
    rw [factored hr he]
    field_simp
  rw [hh,den_full _ (pow_pos (rate_pos hr) _),Nat.coprime_pow_right_iff hj,
    residue,Nat.coprime_prod_left_iff]
  simp only [mem_range]

/-- Unadjusted reduced denominator. All cancellation is confined to the
specified local factors. This also covers the zeroth iterate. -/
theorem raw_den (hr : r < 5) (h : Path (cycle r) b) (j : ℕ) :
    (tangent r (8*j) (b 0)).den = rate r ^ j / Nat.gcd (loss r b j) (rate r ^ j) := by
  have hc : (residue r b j).Coprime (rate r ^ j) :=
    (Nat.coprime_prod_left_iff.mpr (fun i _ => kept_unit hr h i)).pow_right _
  have he : Nat.gcd (loss r b j * residue r b j) (rate r ^ j) =
      Nat.gcd (loss r b j) (rate r ^ j) := by
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
      exact (hc.symm.of_dvd_left (Nat.gcd_dvd_right _ _)).dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
    · exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)
  rw [factored hr (orbit hr rfl h.law),← Nat.cast_mul,den_frac _ (pow_pos (rate_pos hr) _),he]

lemma loss_zero (b : ℕ → ℕ) (j : ℕ) : loss 0 b j = 1 := by
  simp [loss,removed,no_mask,part]

end
end OddGreedy.PowerTest.Jets
