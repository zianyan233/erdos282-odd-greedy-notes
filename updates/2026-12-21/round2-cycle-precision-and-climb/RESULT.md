STATUS: BLOCKED

# Erdős 282 — odd greedy expansions

I did not prove or disprove `Erdos282.erdos_282`. None of the five candidate cycles has been eliminated for all integer starts. In particular I cannot exclude a legal integer path for \((8,11,16,13,16,11,8,13)\). I found no counterexample.

The main new Lean result concerns unbounded numerators with a restriction on each rise. The cycle results apply to paths of unrestricted starting size. Both leave genuine mathematical gaps. No finite lower bound on a cycle start is claimed as progress.

## New results

### Prime choices or cubic drops

Use the original recursion with deletions. Write \(a_i/b_i\) for the reduced remainder at index \(8+i\), and \(d_i\) for the next odd denominator chosen. Suppose \(a_i\) is unbounded and \(a_{i+1}\le a_i+3\) for every \(i\).

[PrimeBands.lean](lean/PrimeBands.lean) proves that at least one of the following occurs.

1. For every \(C,N\) some step \(i\ge N\) erases a prime \(q\ge N\) from \(b_i\) and satisfies \(C a_{i+1}^3<a_i\).
2. For every \(N\) some \(i\ge N\) lowers the valuation in the denominator at a prime \(q\ge N\) and has \(a_{i+1}<16\).
3. There are arbitrarily late intervals \([l,m)\) indexed by arbitrarily large primes \(p\), of length at least \(p^2/36\) and gain at least \(p^2/12\), with **at most \(8\lfloor\log_2 p\rfloor+13\) composite choices**. For some fixed \(K\), any two distinct prime factors \(q<r\) of choices anywhere in the interval satisfy \(q^2<Kr\). Every such \(q\) exceeds \(p\). For each prescribed \(D\) one can require a subinterval of gain at least \(D(p+1)\) consisting entirely of prime choices. That subinterval contains arbitrary prescribed lengths of rises by three in each nonzero class modulo three, separated by a short fall. The numerators on both progressions can simultaneously be required to have arbitrarily many large distinct prime factors.

The second case also forces arbitrarily large ratios \(a_i/a_{i+1}^3\). In particular, under an eventual bound \(a_i\le C a_{i+1}^3\), the third case is necessary. The theorem `bounded_of_no_prime_rise` gives a boundedness test using progressions in just one chosen class. The rise hypothesis starts at index eight. I have no proof that all surviving trajectories satisfy it.

The previous power-drop theorem reached exponents strictly above \(1/3\) at this rise cap. The present alternative treats the endpoint and identifies the prime behavior necessary to evade a drop there. Its main steps are as follows.

* [Spacing](lean/Spacing.lean) combines the first loss of two old primes with the endpoint inequality. This yields a quadratic separation between primes at a common cut.
* [Stock](lean/Stock.lean) counts distinct prime powers above the largest possible cancellation in an entire prefix. The error is controlled by the prefix height, independently of the elapsed time.
* [Count](lean/Count.lean) combines this lower count with an upper count from prime packing. At most \(4(\lfloor\log_2 p\rfloor+1)+2\) choices have multiple distinct prime divisors.
* [Pairs](lean/Pairs.lean) uses the full valuations of consecutive prime powers. If the second has exponent at least two, the two-prime barrier forces a valuation loss landing below 16.
* [Valleys](lean/Valleys.lean) extracts a large net gain with no composite choice. The earlier alignment and fall theorems can be applied inside this one interval.

At shifts \(s\ge6\), [Climb](lean/Climb.lean) and [Alternative](lean/Alternative.lean) also give, under unboundedness and the same rise cap, arbitrarily high runs of choices equal to one modulo three followed by a two. The breaking choice has a prime factor in class two of odd valuation. Every nonempty finite product of translates changes from one to two modulo three at any prescribed positive lag somewhere on an arbitrarily late, high window.

### Exact local information on every candidate cycle

Let \(r\) index the five words in the supplied ceiling-42 classification. For a path \(a_i,b_i\), set \(d_i=(b_i+a_{i+1})/a_i\). Read \(d_i^e\bmod p\) only when \(p\mid a_i\), using the following zero-based phases.

| \(r\) | \(p\) | \(e\) | Selected phases |
|---|---:|---:|---|
| 0 | 13 | 6 | 3, 7 |
| 1 | 29 | 14 | 2 |
| 2 | 29 | 14 | 3, 7 |
| 3 | 23 | 2 | 0, 4 |
| 4 | 37 | 2 | 3, 7 |

For two legal paths starting comparison at a selected index \(n\), agreement over an interval with \(h\) selected edges is equivalent to equality of the two input denominators modulo \(p^{h+1}\). [Branch](lean/Branch.lean) checks the short residue lists in the kernel. [Precision](lean/Precision.lean) proves the exact equivalence for arbitrary lengths, including comparisons of different paths. This reads powers of sparse choices, whereas the earlier metric used full denominator residues.

[Characters](lean/Characters.lean) proves an arbitrarily late disagreement at each lag \(8u>0\), with a new prime whose full power has nontrivial residue under the specified exponent. For the first three words this prime has odd valuation. [Observe](lean/Observe.lean) proves directly on the original recursion that if a nonterminating trajectory is eventually under ceiling 42, then after a shift there is one fixed row for which
\[
 \left(\prod_{k\in S} d_{i+k}\right)^e\bmod p
\]
is not eventually periodic for **any** finite nonempty offset set \(S\). The selected-symbol version follows from `code` and `product_change`. There is no bound on the starting denominator in these results.

## Where closure fails

* **Integer points on the five words.** A fixed integer has eventually zero ordinary digits. The observed residues arise from a nonlinear succession of updates and divisions. Exact recovery of input precision from an observed prefix gives no implication that the observed sequence itself must become periodic. At primes away from all letters the phase and residue form a finite dynamical system. The selected primes divide letters, so division consumes information there.
* **Height versus simultaneous local constraints.** On the first word the previous combined precision factor per turn is \(2^{10}11^2 13^2\). Its logarithm grows linearly in the number of turns. At the moving endpoint the real height is \(\log b_{8j}=\kappa 256^j+O(1)\), with \(\kappa>0\). Comparing those bounds gives no contradiction. The prior transcendence result removes the fixed algebraic target needed for the direct norm approach. Substituting \(h/k\) in the normalized wave brings in \(k^{2^i}Q_i\) before reduction. I obtained no auxiliary-form estimate overcoming that denominator. Fresh prime witnesses prevent treating all choices as units supported on one fixed finite set.
* **Unbounded numerators.** The two-prime crossing bound can fail as an argument when rises exceed three. Even within its scope the proof allows repeated deep drops with arbitrarily long recoveries. There is also no proof that the prime intervals are impossible. Boundedness alone would still leave the periodic paths and possible larger bounded survivors.

## Reproduction and artifacts

* [Paper source](paper/main.tex) and [six-page PDF](paper/main.pdf) give the proofs, quantitative constants and the separate real height analysis.
* [Lean audit](lean/Audit.lean) and [successful build log](verification/lean.log) cover all 97 named local declarations, including 68 lemmas and theorems in 12 proof modules. Every dependency report is a subset of `[propext, Classical.choice, Quot.sound]`. The forbidden-token scan passed.
* [Verification instructions and prior inputs](verification/README.md) document the read-only dependency objects, the pinned checkout, the exclusive Lean lock and the separate exploratory computation. [Search results](verification/search.log) contain no candidate in the six tested ranges. The search concerns a restricted trapping condition and supports no exclusion theorem.

All Lean invocations used `flock /tmp/math-sprint-lean-build.lock`. The upstream target matched commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` before and after verification. The shared formal-conjectures directory was left untouched.
