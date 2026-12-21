import Box42

/-!
# Combining independent kernel checks

The bounds are indices of a proposition. Joining segments consequently
compares the bounds by arithmetic while the large Boolean computation
stays inside the proof of each individual segment.
-/

namespace OddGreedy.Box42
open Sieve

structure Segment (f : ℕ → Bool) (start len : ℕ) : Prop where
  ok : chunk f start len = true

lemma Segment.append {f : ℕ → Bool} {s l r : ℕ} (a : Segment f s l)
    (b : Segment f (s+l) r) : Segment f s (l+r) :=
  ⟨join a.ok b.ok⟩

lemma Segment.complete {G H : Graph} {P : Plan} {n : ℕ}
    (h : Segment (check G H P n) 0 G.size) : valid G H P n = true :=
  assemble h.ok

end OddGreedy.Box42
