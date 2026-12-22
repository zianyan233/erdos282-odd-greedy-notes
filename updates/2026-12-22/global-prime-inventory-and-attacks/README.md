# Odd greedy #282: global prime-inventory bounds and direct core-wall post-mortems

**Status: OPEN_PARTIAL.** These are paper-level mathematical notes archived from December 22, 2026 runs on the odd-denominator greedy variant of [Erdős Problem #282](https://www.erdosproblems.com/282). They do **not** solve HighExclusion or Erdős #282. **No new Lean verification is claimed.**

- [`prime-factorization-rigidity.md`](prime-factorization-rigidity.md): prime-factorization rigidity at the critical cancellation exponent under a fixed rise cap `a_{i+1} ≤ a_i + d` (`η ≥ 2 / (2^{d-1} - 1)`, with bounded composites on macroscopic climbs under positive slack `ε_d`).
- [`unrestricted-prime-inventory.md`](unrestricted-prime-inventory.md): global prime-inventory obstruction **without** a finite rise cap (`liminf W(T)/T^{3/2} ≤ 3`, plus at most one surplus large prime across the entire prefix in the positive-liminf case).
- [`core-wall-postmortems.md`](core-wall-postmortems.md): two brief direct core-wall post-mortems (integral Newton-polynomial rigidity and interlocked continued-fraction square determinants), stating the exact missing objects.

All prior results and existing repository licensing apply unchanged.
