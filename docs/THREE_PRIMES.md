# Uniform growth control on any three primes

**Theorem.** Consider any finite segment of the unrestricted part of an odd greedy expansion. Write \(a_0,\ldots,a_m\) for its positive reduced numerators. Suppose their prime divisors belong to a set of size at most three. Then
\[
             \max_{0\le i\le m} a_i < 36864\,a_0.
\]
The bound is independent of the primes and the length. In particular an unbounded infinite trajectory must use at least four different primes in every tail. The theorem concerns the union of the prime supports over a segment.

This is an elementary paper argument. It uses the identities in [PRIME_SUPPORT.md](PRIME_SUPPORT.md) and the supplementary law \((-2/p)=1\) exactly for odd primes \(p\equiv1,3\pmod8\).

## Odd terms between powers of two

One can drop a final 1 since it cannot be followed by a positive remainder. A single term needs no argument. Thus by parity the support fits inside \(\{2,p,q\}\) with odd primes \(p<q\), adjoining unused primes as needed. Use \(P\) for a positive power of 2 with exponent at least one.

An even term other than a \(P\), flanked by odd terms, must be divisible by precisely one of \(p,q\), since neighboring numerators are relatively prime. The two neighbors must be positive powers of the other prime. Consequently in any stretch free of \(P\)'s, all the odd terms, if there are at least two, are powers of a single prime. Consecutive odd terms in this subsequence have ratio strictly below 4.

For powers of a prime at least 5 this means no increase. For powers of 3 (possible only if \(p=3\)), an increase must be
\[
        X\xrightarrow{1} V\xrightarrow{1} 3X,
        \qquad \tfrac32X<V<2X .
\]
Here arrows are labeled by the full cancellation factor, necessarily 1 by the size inequalities. Since \(X+3X\not\equiv0\pmod8\), identity (2) in the linked proof gives \(V=2q^j\), with \(j\ge1\). Therefore
\[
                3X/4<q^j<X.                                      \tag{1}
\]
Consecutive increases are impossible since the next required power of \(q\) would have ratio strictly between \(9/4\) and 4 to this one. Equality of consecutive powers of 3 is also impossible. It would require a product of cancellation factors equal to 3 by the size bound and the congruence modulo 4. The first factor is prime to 3 because its source is divisible by 3, and the second has even 3-adic valuation because its target is divisible by 3. Thus each nonincrease among powers of 3 loses at least a factor of 3. It follows that **the odd terms in a stretch free of powers of two never exceed three times the first odd term**. If the last exceeds the first, the ratio is exactly 3 and the first comparison must be an increase.

If both \(p,q\) admit \(-2\) as a square, every odd term is 1 or 3 modulo 8. Across a pure power of two \(P\ge4\) the product of the two cancellation factors must be 5 or 7 modulo 8 by (2) of the linked proof, hence the odd term decreases. Across 2 the next odd term must be 3, so cannot increase. Thus throughout the entire segment the only possible increases between odd terms are the transitions \(X\to V\to 3X\) above. After reaching \(3X\), an immediate further increase is impossible. Equality at \(3X\) is impossible by the same argument as above. Before another increase, the odd numerator must therefore descend to a power of 3 at most \(X\). This bounds all odd numerators by three times the first, which suffices.

## Crossing a dyadic interval

Now at least one of \(p,q\) does not admit \(-2\) as a square. Record the pure powers of two visited in the segment, in chronological order. If a level \(B=2^k\) with \(k\ge1\) is crossed upwards, there are consecutive recorded visits \(P,P'\) with \(P\le B<2B\le P'\). Let \(O,O'\) be the first and last odd numerators strictly between these visits. In particular
\[
                     O<2B,\qquad O'>B.                              \tag{2}
\]

If there is only one odd term, then \(P'=2P\), \(P=B\) and both edge factors are 1. By (1) of the linked proof, \(-2\) must be a square modulo each prime dividing that odd term. Thus it must be a pure power of the one eligible prime, if any.

If there is more than one odd term and \(O'\le O\), there is again a pure power of \(p\) or \(q\) in \((B,2B)\), by (2) and the common-prime observation. In the remaining case \(p=3\), \(O=X\) is a power of 3, \(O'=3X\), and (1) applies to \(X\) because the first comparison increases.

Suppose first that \(p\ge5\). Every crossed interval contains a power of \(p\) or \(q\). Eight successive disjoint intervals cannot all be crossed, since their union has endpoint ratio 256 and contains at most four powers of \(p\) and three of \(q\), using \(5^4,7^3>256\).

Suppose instead \(p=3\). Since \(-2\) is a square modulo 3, it is a nonsquare modulo \(q\) in this case. For a crossed interval containing no power of 3, the single-odd-term case is impossible. In the case \(O'\le O\), both \(O,O'\) must be powers of \(q\), and (2) forces equality. But these powers are separated by one or more even terms divisible by 3. Equality across each such term would require cancellation product 3, ruled out at the center divisible by 3. We are left with the case \(O'=3X\). Since \(X<2B\) and \(3X>B\), the absence of a power of 3 in the interval forces
\[
        2B/3<X<B,\qquad 3X/4<q^j<X.                               \tag{3}
\]
Call such an interval missing. In every three successive intervals at least one is missing, since three powers of 3 span a ratio of at least 9. Two adjacent intervals cannot both be missing since the next power after \(X\) in (3) is between \(2B\) and \(3B\).

Consider successive missing intervals in a run of crossed levels. Their level indices differ by 2 or 3. If the difference is 2, the corresponding \(X\)'s have ratio 3 by (3), forcing two powers of \(q\) to have ratio strictly between \(9/4\) and 4, impossible. If the difference is 3, the \(X\)'s have ratio 9, hence the corresponding powers of \(q\) have ratio strictly between \(27/4\) and 12. Since \(q\ge5\) is prime, this ratio must be 7 or 11. Three successive missing intervals are impossible, since then the first-to-last ratio of the powers of \(q\) would be either 49 or 121, whereas (3) requires it to be strictly between \(243/4\) and 108. Thus at most two intervals are missing. Nine successive levels cannot all be crossed.

## Combining the bounds

If the first pure power of two visited is \(P_0\), no later visit can exceed \(256 P_0\). Reaching \(512 P_0\) would cross nine successive levels, even if some were crossed in a single jump. Before the first visit, the first odd numerator is below \(2a_0\), subsequent odd numerators are at most three times that one, and each succeeding even numerator is less than twice its predecessor. Thus the whole initial portion, including \(P_0\) if present, is below \(12a_0\). The identical estimate starting at each visited \(P\) bounds the portion until the next visit or the end by \(12P\). The desired constant is \(12\cdot256\cdot12\). \(\square\)

This leaves open bounded trajectories. Indeed the eight-term word studied in [CYCLE.md](CYCLE.md) uses only the three primes \(2,11,13\), and every finite repetition of it occurs.
