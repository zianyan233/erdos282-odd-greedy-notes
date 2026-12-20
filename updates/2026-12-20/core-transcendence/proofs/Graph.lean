import Sieve

/-!
# A rank certificate for successive graphs of overlapping windows

A vertex records its window and an interval of possible successors.
Every transition either decreases rank, is impossible by the residue
sieve, or gives a vertex in the next graph. Strict decreases cease on
an infinite path. No strong connectivity algorithm is trusted.
-/

namespace OddGreedy.Sieve
open Forced Filter Erdos282 PowerTest

def packed (bits data i : ℕ) := (data >>> (bits*i)) % (1 <<< bits)

/-- An interval packs the start in the low 16 bits and the length above. -/
def inside (s j : ℕ) : Prop := s % 65536 ≤ j ∧ j < s % 65536 + s / 65536

def interval (s : ℕ) (f : ℕ → Bool) := every (fun j => f (s%65536+j)) (s/65536)

lemma interval_ok {s j : ℕ} {f : ℕ → Bool} (h : interval s f = true)
    (hj : inside s j) : f j = true := by
  unfold inside at hj
  simpa only [Nat.add_sub_of_le hj.1] using every_iff.mp h (j-s%65536) (by omega)

structure Graph where
  size : ℕ
  data : ℕ → ℕ

def Graph.adj (G : Graph) (x : ℕ) := G.data x % 16777216
def Graph.code (G : Graph) (x : ℕ) := G.data x / 16777216

structure Plan where
  row : ℕ → ℕ
  link : ℕ → ℕ

def Plan.span (P : Plan) (x : ℕ) := P.row x % 16777216
def Plan.rank (P : Plan) (x : ℕ) := P.row x / 16777216 % 65536
def Plan.dest (P : Plan) (x y : ℕ) := P.link (P.row x / 1099511627776 + y)

def put (H : Graph) (s r z w : ℕ) : Bool :=
  z < H.size && s % 65536 ≤ z && z < s % 65536 + s / 65536 &&
  H.adj z == r && H.code z == w

def check (G H : Graph) (P : Plan) (n x : ℕ) : Bool :=
  interval (G.adj x) fun y =>
    let z := P.dest x y
    let w := G.code x % 4096 + 4096 * G.code y
    P.rank y < P.rank x ||
    (P.rank y == P.rank x && put H (P.span x) (P.span y) z w) ||
    blocked z w (n+2)

def chunk (f : ℕ → Bool) (start len : ℕ) := every (fun i => f (start+i)) len

lemma join {f : ℕ → Bool} {start l r : ℕ} (a : chunk f start l = true)
    (b : chunk f (start+l) r = true) : chunk f start (l+r) = true := by
  apply every_iff.mpr
  intro i hi
  by_cases h : i < l
  · exact every_iff.mp a i h
  have he := every_iff.mp b (i-l) (by omega)
  rwa [show start+l+(i-l) = start+i by omega] at he

def valid (G H : Graph) (P : Plan) (n : ℕ) := every (check G H P n) G.size

lemma assemble {G H : Graph} {P : Plan} {n : ℕ}
    (h : chunk (check G H P n) 0 G.size = true) : valid G H P n = true := by
  apply every_iff.mpr
  intro i hi
  simpa only [Nat.zero_add] using every_iff.mp h i hi

/-- Initial labels are all reduced steps in the box. The range for g
is deliberately rounded up by one. -/
def beginCheck (G : Graph) (start lookup : ℕ → ℕ) : Bool :=
  every (fun a => every (fun c => c < 2 ||
    every (fun g => g%2 == 0 || 2*a ≤ g*c || (a+c)%2 == 0 || a.gcd (g*c) != 1 ||
      put G (start a) (start c) (lookup (64*a + c) >>> (10*g) % 1024)
        (a+64*g+4096*c)) (2*a/c+1)) 34) 34

def fits (u q : ℕ → ℕ) (n : ℕ) (G : Graph) : Prop :=
  ∃ f : ℕ → ℕ, ∃ N, ∀ i ≥ N, f i < G.size ∧
    inside (G.adj (f i)) (f (i+1)) ∧ G.code (f i) = window u q i (n+1)

variable {G H : Graph} {P : Plan} {n : ℕ} {u v d q : ℕ → ℕ}

lemma put_ok {s r z w : ℕ} (hp : put H s r z w = true) :
    z < H.size ∧ inside s z ∧ H.adj z = r ∧ H.code z = w := by
  simp only [put,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hp
  exact ⟨hp.1.1.1.1,⟨hp.1.1.1.2,hp.1.1.2⟩,hp.1.2,hp.2⟩

lemma Trace.beginFits (t : Trace u v d q) {start lookup : ℕ → ℕ}
    (h : beginCheck G start lookup = true) : fits u q 0 G := by
  let f := fun i => lookup (64*u i + u (i+1)) >>> (10*q i) % 1024
  have he (i) : f i < G.size ∧ inside (start (u i)) (f i) ∧
      G.adj (f i) = start (u (i+1)) ∧ G.code (f i) = window u q i 1 := by
    have s := t.step i
    have hk := every_iff.mp (every_iff.mp h (u i) (Nat.lt_succ_of_le (t.hi _)))
      (u (i+1)) (Nat.lt_succ_of_le (t.hi _))
    rw [Bool.or_eq_true,decide_eq_true_eq] at hk
    have hg : q i < 2*u i/u (i+1)+1 :=
      Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by have := t.lo (i+1); omega)).mpr s.gap.le)
    have hl := every_iff.mp (hk.resolve_left (not_lt.mpr (t.lo _))) _ hg
    simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at hl
    exact put_ok (hl.resolve_left (by
      have := Nat.odd_iff.mp s.odd.1
      have := s.gap
      have := (t.bounds i).2.2
      have := s.reduced.gcd_eq_one
      omega))
  refine ⟨f,0,fun i _ => ⟨(he i).1,?_,(he i).2.2.2⟩⟩
  rw [(he i).2.2.1]
  exact (he (i+1)).2.1

lemma Trace.refineFits (t : Trace u v d q) (h : fits u q n G)
    (hv : valid G H P n = true) : fits u q (n+1) H := by
  classical
  obtain ⟨f,N,hf⟩ := h
  let r i := P.rank (f i)
  let g i := P.dest (f i) (f (i+1))
  have step (i) (hi : N ≤ i) : r (i+1) < r i ∨
      r (i+1) = r i ∧ put H (P.span (f i)) (P.span (f (i+1))) (g i)
        (window u q i (n+2)) = true := by
    have ch := every_iff.mp hv _ (hf i hi).1
    unfold check at ch
    have hp := interval_ok ch (hf i hi).2.1
    have ew : G.code (f i) % 4096 + 4096 * G.code (f (i+1)) = window u q i (n+2) := by
      rw [(hf i hi).2.2,(hf (i+1) (by omega)).2.2,(t.digits i n).2.2.2.2]
      rfl
    dsimp only at hp
    rw [ew,Bool.or_eq_true] at hp
    have hk := hp.resolve_right (t.sound _ _ _)
    simpa only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] using hk
  have hex : ∃ z, ∃ i ≥ N, r i = z := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨J,hJ,he⟩ := Nat.find_spec hex
  have hold (i) (hi : J ≤ i) : r i = Nat.find hex := by
    induction i, hi using Nat.le_induction with
    | base => exact he
    | succ i hi ih =>
      have hl := Nat.find_min' hex (show ∃ j ≥ N, r j = r (i+1) from ⟨i+1,by omega,rfl⟩)
      rcases step i (by omega) with hh|hh
      · omega
      exact hh.1.trans ih
  have hg (i) (hi : J ≤ i) := put_ok ((step i (by omega)).resolve_left
    (by rw [hold i hi,hold (i+1) (by omega)]; omega)).2
  refine ⟨g,J,fun i hi => ⟨(hg i hi).1,?_,(hg i hi).2.2.2⟩⟩
  rw [(hg i hi).2.2.1]
  exact (hg (i+1) (by omega)).2.1

def finalCheck (G : Graph) := every (fun i => decide (headA (G.code i) ≤ 16)) G.size

lemma Trace.finish (t : Trace u v d q) (h : fits u q n G) (hc : finalCheck G = true) :
    ∃ N, ∀ i ≥ N, u i ≤ 16 := by
  obtain ⟨f,N,hf⟩ := h
  refine ⟨N,fun i hi => ?_⟩
  have he := of_decide_eq_true (every_iff.mp hc _ (hf i hi).1)
  rwa [(hf i hi).2.2,(t.digits i n).1] at he

def Collapse := ∀ {u v d q : ℕ → ℕ}, Trace u v d q → ∃ N, ∀ i ≥ N, u i ≤ 16

theorem lower_ceiling (h : Collapse) {x : ℚ} (hx : x ∈ Set.Ioo 0 1) (ho : Odd x.den)
    (hf : ¬ (greedyUnitFractionRem {n | Odd n} x =ᶠ[atTop] 0))
    {T : ℕ} (ht : ∀ i ≥ T, U x i ≤ 33) : ∃ N, ∀ i ≥ N, U x i ≤ 16 := by
  let L := max 6 T
  have h₆ (i) : 6 ≤ L+i := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have he (i) : ∃ d q, Step (U x (L+i)) (V x (L+i)) (U x (L+(i+1)))
      (V x (L+(i+1))) d q := (tail_info (ready_inf hx ho hf (h₆ i))).2.2
  choose d q hdq using he
  obtain ⟨N,hN⟩ := h (show Trace (fun i => U x (L+i)) (fun i => V x (L+i)) d q from
    ⟨fun i => two_inf hx ho hf (h₆ i),
      fun i => ht _ ((le_max_right _ _).trans (Nat.le_add_right _ _)),hdq⟩)
  refine ⟨L+N,fun i hi => ?_⟩
  simpa only [Nat.add_sub_of_le (show L ≤ i by omega)] using hN (i-L) (by omega)

end OddGreedy.Sieve
