# The exact finite growth thresholds by number of numerator primes

For a finite segment of the positive odd greedy remainders after the choice has become unrestricted, consider the gain \(\max_i a_i/a_0\). Count the union of all numerator prime supports on the segment. Restrict the ratio of each step by \(a_{i+1}/a_i\le\lambda\), for \(1\le\lambda\le2\).

| Number of primes allowed in total | Values of \(\lambda\) giving a uniform bound on gain |
|---|---|
| At most three | All, by the [earlier three-prime theorem](repo-latest/docs/THREE_PRIMES.md) |
| Four | Exactly \(1\le\lambda\le\sqrt2\), by the [four-prime theorem](R3_FOUR.md) and [arbitrary walks](R3_WALKS.md) |
| Five or more | Exactly \(\lambda=1\) |

Here uniform means independent of the primes, exponents, starting fraction, cancellations and segment length. The negative direction uses actual rational inputs, allowing the starting denominator to depend on the length. Below is the construction proving the last row. It uses only five specific primes, all cancellations one and just two primes in each individual numerator. The proof does not claim the existence of any infinite ordinary expansion.

## 1. A word with independently selectable heights

Use the fixed support \(\{2,7,11,17,31\}\). At each phase modulo eight prescribe a product of two prime powers by this table. The two displayed exponents are *initial values*. Increase either or both by arbitrary nonnegative multiples of 30, independently at all occurrences.

| Phase | Product |
|---:|---|
| 0 | \(2^3 11^1\) |
| 1 | \(7^2 17^2\) |
| 2 | \(2^3 31^1\) |
| 3 | \(7^1 17^1\) |
| 4 | \(2^3 11^1\) |
| 5 | \(7^2 17^1\) |
| 6 | \(2^3 31^7\) |
| 7 | \(7^1 17^2\) |

For every infinite word so obtained with \(a_{i+1}<2a_i\), the local equations
\[
                   a_i d_i=b_i+a_{i+1},\qquad b_i d_i=b_{i+1}
\]
admit a common profinite solution for the entire word, with \(b_i,d_i\) units at all five primes. Every finite prefix is attained by infinitely many ordinary positive rational inputs with exactly these reduced numerators and no cancellation.

Assume this assertion momentarily. The logarithms of the attainable products in each row approximate all large targets from strictly above with error tending to zero. Indeed the ratio of the two logarithmic increments is irrational. For any fixed tolerance, take finitely many allowed powers of the first prime whose logs modulo the second increment meet every open arc of that length. A sufficiently large target then allows the second exponent to be chosen so that the log is in the prescribed open interval above the target. This holds uniformly over the eight rows.

For any \(\lambda>1\), start sufficiently high and always choose the least permitted next numerator strictly larger than the current one. Each ratio is below \(\min(2,\lambda)\). The integers increase strictly and hence go to infinity, and the ratios tend to one. This proves that the uniform gain bound fails, with a single prescribed numerator sequence and varying ordinary starting denominators. The positive jumps here are unbounded by sparsity of the allowed products, so the [bounded-jump monotone theorem](repo-latest/lean/WindowCutoff.lean) does not decide this example.

There is also a nonmonotone option. For any sufficiently large constant \(H\), select at time \(i\) the least permitted product strictly above \(H+i\). Then \(a_i/(H+i)\to1\). By increasing \(H\) one can require every successive ratio and its reciprocal below any fixed \(\lambda>1\). This sequence is unbounded and has infinitely many decreases. Otherwise adjacent terms of opposite parity would force eventual strict increase, impossible since the allowed entries up to \(T\) number \(O((\log T)^2)\). Arbitrary choices in short log intervals above \(H+i\) also work, with the intervals shrinking sufficiently slowly by the finite-net argument. For example choosing on alternate phases slightly above and slightly below \(\log(H+i)\), with errors tending to zero but larger than \(2/(H+i)\), forces infinitely many decreases.

## 2. Proof of the local assertion

At a source \(A\) with next numerator \(C\) and next denominator \(b'\) solve backwards using
\[
                 b(b+C)=A b',\qquad A d^2-Cd=b',\quad b=Ad-C.
\]
At primes dividing \(A\), the second equation has a simple unit root for each unit \(b'\). It restores the residue \(b\equiv-C\) modulo the entire prime part of \(A\). In the first equation with \(A,b'\) units both factors on the left are units. A nonzero derivative modulo a prime permits arbitrary lifting of an initial root by successively solving for the next digit.

At **2**, each even numerator is a multiple of 8 and successive odd numerators have residues 1 and 7 in alternating order modulo 8. Consequently at every odd source \(A\), with even target \(C\) and following odd numerator \(A'\), the equation
\[
                   (b+C/2)^2=C^2/4+A b'\equiv-AA'\equiv1\pmod8
\]
has odd solutions. Here the solve at \(C\) gave \(b'\equiv-A'\bmod8\). The existence of a square root of any such unit follows by correcting an odd root modulo \(2^k\) by adding 0 or \(2^{k-1}\) to solve modulo \(2^{k+1}\), for \(k\ge3\).

At **7 or 17**, precisely the odd numerators are divisible by the chosen prime. If \(E,E'\) are successive even numerators, the first equation at \(E\) requires a root of \(-EE'\) modulo the prime. The square class is that of \(-11\cdot31\), since the exponents of 2 have even sum and the exponents of 11 and 31 are odd. This is a nonzero square at both primes, with residues 2 and 16 respectively. The roots lift.

At **11 and 31** all the nonzero numerator residues in the table are unchanged by the allowed exponent increments. Start at a phase \(j\) divisible by the chosen prime in the sense that its numerator is divisible by that prime. The next five numerator residues are \(A,B,C,0,D\). At the zero source the second equation gives the input denominator \(-D\) modulo the prime. At the preceding three sources \(A,B,C\) use residues \(x,y,z\) for their input denominators. Direct substitution gives
\[
 x(x+B)=Ay,\quad y(y+C)=Bz,\quad z^2=-CD
\]
in the corresponding field, with all roots and all derivatives nonzero.

| \(j\) | Prime | \(A,B,C,D\) | \(x,y,z\) | \(2x+B,2y+C,2z\) |
|---:|---:|---|---|---|
| 0 | 11 | 4, 6, 9, 8 | 6, 7, 4 | 7, 1, 8 |
| 2 | 31 | 26, 26, 27, 8 | 6, 5, 30 | 7, 6, 29 |
| 4 | 11 | 8, 10, 10, 4 | 4, 7, 2 | 7, 2, 4 |
| 6 | 31 | 8, 26, 25, 26 | 11, 16, 30 | 17, 26, 29 |

The [finite residue check](experiments/r3_five.py) verifies all four rows and the preceding square tests. Lift backwards, then apply the second equation at \(j\) and repeat. For the initial partial block at 31 use just the relevant final part of the row at phase 6. Only the listed residues were needed, so the lifts work with any sequence of the allowed exponent increases.

These lifts give arbitrarily long finite solutions. The nested closed sets of compatible unit coordinates have nonempty intersection in the product of compact local unit groups. At all other primes any integral starting coordinate gives integral forward coordinates. Through a finite horizon the unit tests are open conditions on the initial denominator, as all coordinates are rational polynomials in this input. The [finite realization argument](R3_WALKS.md#infinite-compatibility-and-finite-ordinary-starts) now gives positive ordinary inputs \(a_0/b_0\) with \(b_0>2a_0\) and the actual distinct odd greedy choices. This proves the assertion.

## 3. The remaining quantifier

Uniform gain is a finite question. A growing sequence admitted by all finite tests can still have no ordinary starting denominator common to every horizon. There is a direct diagonal illustration. In the increasing construction take the two smallest permitted products above each current term. Both ratios still tend to 1 and stay below the target cap from a sufficiently high start, by using two disjoint finite nets. Enumerate the positive integer denominators. At step \(j\), exclude the next term of the actual expansion from the \(j\)-th denominator with numerator \(a_0\), if that expansion has agreed so far. Choose the other option, breaking ties by taking the smaller when there is no exclusion. The resulting single increasing word passes every finite test and has no common ordinary start. This exclusion concerns the deliberately chosen word alone. Neither the unrestricted increasing construction nor the nonmonotone examples settle nontermination.
