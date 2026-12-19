# Erdős #282 (odd denominators): pause checkpoint

**Status: OPEN_PARTIAL.** This update records a paper argument and finite exact checks, not a Lean proof of the new claims. It does not settle [the original distinct-unused odd greedy problem](https://lefttosolve.com/p/Erdos282.erdos_282).

## A fixed-trajectory smoothness restriction

Start at a positive reduced remainder a₀/B₀ with odd B₀, after all previously used odd labels have fallen below the current least admissible label. Assume that first label is at least 5. While the trajectory remains positive, let dᵢ be its actual least unused odd label, gᵢ = gcd(aᵢdᵢ − Bᵢ, Bᵢdᵢ), and let Gₙ be the product of gᵢ over 0 ≤ i < n. The notation (x)ₛ means the part of x supported on a finite set S of primes.

**Claim.** At a positive cut n, every earlier label with (dᵢ)ₛ > (Gₙ)ₛ uniquely supplies the entire current power of at least one prime of S that still divides Bₙ. Here “uniquely” means that no other earlier label, nor B₀, is divisible by that full current prime power. In particular, the number of such labels is at most the number of primes of S that divide Bₙ.

**Proof.** The exact denominator recurrence gives BₙGₙ = B₀∏dᵢ, and Bₙ divides lcm(B₀,d₀,…,dₙ₋₁). For each p in S dividing Bₙ, assign the full p-power of Bₙ to any one source supporting it, choosing from B₀ and the earlier dᵢ. The product of the unused S-parts over all sources is exactly (Gₙ)ₛ, independently of those choices. If a given label were never the unique possible source of a current p-power, every assignment could be chosen away from it. Its entire S-part would then be unused, at most (Gₙ)ₛ. The contrapositive proves the claim; two labels cannot be the unique source for the same prime.

**Consequence.** On any hypothetical infinite trajectory from that fixed cut, for each fixed S and θ > 0 the number of i < N with log((dᵢ)ₛ) ≥ θ log(dᵢ) is O(1 + |S| log* N), with the implied constant allowed to depend on the cut and θ. Indeed the strict positive remainder after d is less than 2/[d(d−2)] < 1/d for d ≥ 5. The next eligible label is therefore larger than every used label, and dᵢ₊₁ > dᵢ²/4. Also gᵢaᵢ₊₁ = aᵢdᵢ − Bᵢ < 2aᵢ, so Gₙ < 2ⁿa₀. Consequently log dᵢ ≥ log 4 + 2ⁱ log(d₀/4). For sufficiently large t, take H(t) = floor(c·2ᵗ) with 0 < c < θ log(d₀/4)/(2 log 2). At the positive cut H(t), every qualifying label in [t,H(t)) has S-part greater than (G_{H(t)})ₛ. Each such interval contributes at most |S| labels. Iteration t ↦ H(t) covers all late indices using O(log* N) intervals (two iterations dominate t ↦ 2ᵗ for large t).

**What remains open.** The result permits arbitrarily sparse recurrences and moving prime sets. It does not show termination and does not produce a nonterminating input.

The companion [integer replay](../verification/verify_pause_checkpoint.js) checks the denominator product, the cancellation budget, and the unique-source implication on finite positive traces. It is not a test of the infinite-trajectory statement.
