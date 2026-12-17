# Odd greedy expansions and the first recurring numerator pattern

**Status — OPEN.** I did not prove or disprove Stein's conjecture. I obtained an exact Lean reformulation, restrictions on the prime factors and growth of hypothetical infinite orbits, and a sharp cutoff for how small the reduced numerators of arbitrarily long finite runs can be. The detailed proofs are linked below. These results are from this investigation, with no claim of priority.

## Exact reduction

Write the positive remainder before step \(i\) as \(a_i/b_i\). For an unrestricted odd greedy step with positive successor, let \(g_i\) denote the amount canceled and \(n_i\) the denominator selected. The arithmetic equations are
\[
 b_i+g_i a_{i+1}=a_i n_i,\qquad
 g_i b_{i+1}=b_i n_i,\qquad 0<g_i a_{i+1}<2a_i .
\]
For reduced remainders take the full gcd. To do no reduction, take \(g_i=1\).

[Bridge.lean](proofs/Bridge.lean) proves
```lean
theorem reduction_exact :
    (type_of% @Erdos282.erdos_282) ↔ ¬ InfiniteTrace
```
inside the namespace `OddTrace`. The right-hand predicate \(\mathrm{InfiniteTrace}\) asserts existence of natural number sequences satisfying the equations with \(g_i=1\), every \(n_i\) odd, \(b_0\) odd, and \(0<2a_i<b_i\) for all \(i\). The sequences in this version need not be reduced.

The proof handles the exclusions in the supplied recursive definition. If every eligible odd denominator is still available and the remainder is below \(1/2\), the gap inequality verifies minimality and the next choice is strictly larger. Otherwise one can strip off an initial consecutive prefix. Continuing through all of \(3,5,7,9,11,13,15\) would subtract more than 1. Thus a nonterminating orbit would yield a small unrestricted state. In the opposite direction the theorem `OddTrace.replay` allows cancellation factors and identifies the exact remainder after every positive number of choices.

## Looking at the primes of the numerators

The main idea for large numerators is to record returns to **pure powers of two**. The intervening odd numerators control which dyadic intervals the trajectory can cross. A prime dividing a new reduced numerator can appear in the cancellation only to even order. Coupled with the two-step congruence
\[
 a_i n_i^2+g_i g_{i+1}a_{i+2}\equiv0\pmod{2a_{i+1}},
\]
this gives constraints even if the exponents of the prime factors are unbounded.

* [Uniform three-prime bound](THREE_PRIMES.md). In any finite ordinary segment whose reduced numerators use at most three primes **in total**, the largest numerator is less than \(36864\) times the first. In the most delicate case, crossing an interval \((2^k,2^{k+1})\) with no power of 3 requires a power of another prime in a specified short interval relative to a power of 3. Three successive such requirements are incompatible.
* [Prime support obstruction](PRIME_SUPPORT.md). For every prime \(q\ge5\) with \(q\equiv2\pmod3\), no infinite run can eventually use only \(2,3,q\) in its reduced numerators. This includes all powers and products of \(2,3,5\). The proof shows that between successive gains of one in the exponent of a pure power of two, the exponent must lose at least two. It accounts for nontrivial cancellation. No fixed two primes can support an infinite tail either.
* [Record inequality](RECORDS.md). In an unbounded trajectory, let \(U(H)\) be the largest upward jump up to the first crossing of \(H\), and \(D(H)\) the number of distinct primes whose squares divide some cancellation up to that crossing. Then
\[
 U(H)+D(H)\ge\log_2\log H-O(1+\log\log\log H).
\]
The proof assigns entire prime powers of the reduced denominator to the factors of an unreduced denominator, then uses the primes that survive to exclude a consecutive interval of possible numerators. Even allowing arbitrary cancellations, an unbounded reduced trajectory must jump up by at least 3 infinitely often.

These are paper proofs. [verify_support.py](verify_support.py) supplies independent finite checks of the first two arguments.

## The first recurring pattern

[The classification, counting proof and lifting construction](CYCLE.md) give a concrete smaller problem that still resists the argument. For an infinite ordinary tail with all reduced numerators at most 31, by step 234 the numerator sequence would have to repeat
\[
                         8,11,16,13,16,11,8,13
\]
up to rotation, without further cancellation. The classification uses a reproducible finite computation. [verify_windows.py](verify_windows.py) tracks all locally possible denominator residues for overlapping words and checks that exactly eight rotations remain. In particular there is no infinite tail staying below 16.

**The cutoff 16 is sharp for arbitrarily long finite runs.** For instance \(8/30179984397\) follows this word for eight steps and returns to numerator 8 with a different denominator. The construction realizes any finite number of repetitions by ordinary positive rationals. A family with explicit end conditions has density \(1/(484\cdot40898^N)\) among positive integer denominators for \(N\) full cycles. [verify_cycle.py](verify_cycle.py) checks the one-cycle counts and constructs and replays examples up to 160 transitions.

Here is the arithmetic distinction between a repeating numerator sequence and an integer orbit. At the start of each four-step block, one of just two residues of \(b_i\bmod13\) is possible. Each such choice fixes one more base-13 digit of the starting denominator. [Code13.lean](proofs/Code13.lean) proves a bound of \(2^k\) distinct starts in an interval of diameter less than \(13^k\) for a given sequence of \(k\) block phases. It also proves that the infinite bit sequence on a growing orbit cannot repeat a suffix in matching phases. The paper argument pulls the bound back through a bounded transient, including critical points of the quadratic maps. The result is
\[
 \#\left\{a/b\in(0,2/3): b\le X\text{ odd, reduced, infinite with all }a_i\le31\right\}
       = O\left(X^{\log_{13}2}\right).
\]
The exponent is about 0.2702. This count is for inputs bounded from the start.

## The gap

For the word above the compatible constraints at 2, 11 and 13 define three sets of infinite digit sequences. Every finite set of initial conditions from the construction has positive integer representatives by the Chinese remainder theorem. To disprove the conjecture by this word one would need **one positive integer** satisfying the conditions at every depth. Its digits in all three bases must eventually be zero, even though the *branch choices* at 13 must not be eventually periodic. There is no contradiction between those two statements in the arguments here. A zero-density estimate also permits isolated starts.

Excluding this word would still leave larger bounded trajectories and trajectories with unbounded numerators. The prime-support argument stops when an interval between powers of two can use several different odd primes on both sides of the same even numerator. The record estimate permits frequent large jumps or the loss of old denominator primes through square factors. I do not have a mechanism excluding all these cases.

## Additional results

| Note | Scope |
|---|---|
| [Alternation](bounded/alternation.md) | A paper bound of \(O_\varepsilon(X^{2/3+\varepsilon})\) for sufficiently long alternating two-numerator prefixes, uniform over both numerators for denominators at most \(X\). |
| [Sparse digits](counter/DIGITS.md) | Lower bounds on digit counts along a subsequence, and an obstruction to descriptions by bounded sums of powers with small signed coefficients. |
| [Near-geometric growth](independent/SLOPES.md) | A sieve bound on starting numerators permitting stretches close to certain rational growth rates. |
| [Near doubling](independent/DEFECTS.md) | A finite C++ graph calculation bounds consecutive steps without cancellation and with \(2a_i-a_{i+1}\le19\) by 1852. |
| [Unreduced jumps](independent/JUMPS.md) | A paper lower bound for the limsup of upward jumps when the unreduced numerators are unbounded. |

## Context and dependencies

The [problem page](https://www.erdosproblems.com/282) and [Erdős and Graham's text, p. 30](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=26) give the background. [Pihko's second paper](https://www.fq.math.ca/Papers1/48-3/Pihko.pdf) constructs long increasing numerator runs. Related prior work includes the [reduction between greedy conventions](https://www.erdosproblemaday.com/report/282) and the [Jacobi-symbol return law](https://aixiv.online/abs/2612.01527). The latter law for steps without cancellation is derived in the slope note. No proposed solution from the literature is assumed.

Standard arithmetic facts used in the notes include the Chinese remainder theorem for pairwise coprime moduli, the fact that the order of an element of a finite group divides the group order, and quadratic reciprocity. Explicitly, for coprime odd positive integers \(u,v\) the Jacobi symbols satisfy
\[
 (u/v)(v/u)=(-1)^{(u-1)(v-1)/4},\quad
 (-1/v)=(-1)^{(v-1)/2},\quad (2/v)=(-1)^{(v^2-1)/8}.
\]
The estimates and lifting arguments used in the main results are given in the notes. No unproved number-theoretic conjecture is used.

## Verification

Run `./verify.sh >verify.log 2>&1` from this workspace to reproduce [the transcript](verify.log). The Lean files are compiled separately under the requested lock at the pinned commit. Only the theorems in those files carry Lean verification. The classifications in Python and C++ are computer-assisted results. The remaining scripts provide finite sanity checks, with their scope stated above.
