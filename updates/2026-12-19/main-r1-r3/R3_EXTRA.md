# Arbitrary cancellations on a tail supported on two odd primes and 2

**Theorem.** Suppose all sufficiently late reduced numerators of an infinite odd greedy expansion have prime divisors in \(\{2,p,q\}\), where \(p,q\) are distinct primes at least 5. Then the following statements hold on a further tail, with **no hypothesis on the cancellations**.

* If there are finitely many pure powers of two, the odd numerators are all equal and each pair of consecutive edges from one odd term to the next has cancellation product 3.
* Otherwise, the pure powers of two visited lie in at most three consecutive dyadic levels \(D,2D,4D\). Between consecutive visits all odd terms are equal. The two outer edge factors have product strictly below 16. Between equal odd terms inside such an excursion the product is 3.

Consequently every sufficiently late cancellation is at most 15. If at most two dyadic levels recur, this improves to 7. Combining with [the case of 3](R3_INTERSECTION.md), **every infinite trajectory eventually supported on any three primes has all sufficiently late cancellations at most 15**. The earlier support theorem for two primes excludes smaller prime sets. The assertion concerns eventual support on a *fixed* set.

Use the edge notation and identity (1) of [the companion proof](R3_INTERSECTION.md). Write \(H=\{1,3\}\) in the unit group modulo 8. Two odd terms \(A,B\) separated by an even center divisible by 4 satisfy \(A+fg B\equiv0\pmod8\), where \(f,g\) are the two intervening cancellation factors. Thus if \(fg\in H\bmod8\), the residues of \(A,B\) belong to opposite cosets of \(H\).

## Excursions between dyadic levels

Call a pure power of two dyadic. Every even term is at least 4 since an odd successor is at least 5. When an even center is not dyadic, its odd neighbors are powers of the same prime \(r\), one of the two odd primes. Their ratio is strictly less than 4, so they cannot increase. If they are equal to \(U\), the two factors have product 3 by the size bound and (1) modulo 4. The center is then \(2Z\), where \(Z\) is a positive power of the other prime \(s\). Indeed a center divisible by 4 would contradict (1) modulo 8. The size inequalities and the square test at \(2Z\) give
\[
 Z\in(U/4,U/3)\ \cup\ (3U/4,U),\qquad (-3/s)=1.                \tag{E1}
\]
This proves the first assertion of the theorem, by eventual constancy of a nonincreasing sequence of positive integers.

In the rest of the proof dyadic visits occur infinitely often. At least one of the odd primes has \((-2/r)=-1\). Otherwise all odd terms would lie in \(H\bmod8\), and each dyadic center would force a product at least 5, hence a strict decrease of the odd terms. A dyadic visit followed by the next one will be called an excursion, from \(D\) to \(D'\). Write \(U,V\) for its first and last odd terms, \(f,g\) for the first and last edge factors. All its odd terms are nonincreasing. In an excursion with several odd terms they are powers of a single prime. Thus
\[
              D'/D < \frac{4V}{fgU}\le\frac4{fg}.                \tag{E2}
\]
In particular an ascent must have \(D'=2D\), \(f=g=1\), and all odd terms equal to one \(U\in(D,2D)\). For a constant-odd-term excursion with \(m\) internal even centers and prime \(r\mid U\), assume \(r\nmid fg\). Then multiplication of the tests (1) modulo \(r\) gives
\[
     \left(\frac{-fgDD'}r\right)\left(\frac{-3}r\right)^m=1.     \tag{E3}
\]
The internal centers enter squared and the inner pairs of factors each contribute 3. The condition \(r\nmid fg\) holds in each application below, where \(fg\) is 1 or 3.

An ascent through a mixed \(U\) would be direct and would require both primes to admit \(-2\). Hence every ascent uses a pure power of some \(r\). By (E3) either
\[
    (-2/r)=1,\quad\text{or}\quad (-2/r)=(-3/r)=-1
       \ \text{and}\ (-3/s)=1                                  \tag{E4}
\]
with the latter condition on the other prime \(s\) coming from (E1). Recall \((-3/r)=1\) exactly for \(r\equiv1\pmod3\), by the criterion for a nontrivial cube root of unity.

## Why there are at most three levels

Suppose two adjacent dyadic intervals \((D,2D),(2D,4D)\) are both crossed upwards, in either chronological order. Their ascent powers belong to distinct primes, since the ratio lies strictly between 1 and 4. By (E4) one prime \(p\) satisfies \((-2/p)=(-3/p)=1\), and the other \(q\) satisfies \((-2/q)=(-3/q)=-1\). In particular \(p\ge19\). The ascent at the \(q\)-power \(Y\) uses a \(p\)-power \(Z\) as in (E1). With \(X\) the ascending \(p\)-power, we have \(1/4<X/Z<16\), so \(X=Z<Y\). Thus the lower interval uses \(p\), the upper uses \(q\). Three successive intervals cannot all be crossed upwards.

It follows that the dyadic visits are bounded, since each upward move doubles the level. Discard all levels seen only finitely often. The remaining levels are at most three consecutive ones, since every interval between the smallest and largest recurrent levels must be crossed upwards.

A constant level allows no excursion with \(U>V\) by (E2). We next exclude such a strict drop within any excursion even when two or three levels recur. This will leave only excursions with equal odd terms, proving the theorem by (E2).

## Two recurrent levels

Denote the levels by \(L,2L\). A strict drop requires \(U/V<8\), so the excursion descends from \(2L\) to \(L\), \(U=qV\) with \(q=5\) or 7, and \(f=g=1\) by (E2). Thus
\[
                   L/2<V<4L/q,\qquad qL/2<U<4L .
\]
The recurring ascents use the other prime \(p\), with a single possible value \(X\in(L,2L)\), since no \(q\)-power lies in that interval. Excursions staying at one level have constant odd term and \(fg=1\) or 3. At a level \(D\) this constant lies in \((D/2,2D)\), containing at most one power of each prime. For \(D=L\) the only pure choices are \(X,V\), and for \(D=2L\) they are \(X,U\). Mixed choices require \(m=0\) in (E3).

### A drop by 5

Here \(p\) admits \(-2\) by (E4), since \((-3/5)=-1\). The level \(L\) is at least 8 because \(V\ge5\) and \(V<4L/5\). An excursion staying at \(L\) through \(V\) cannot have internal even centers. Such a center would require a \(p\)-power in the intervals (E1). It would also require \((-3/p)=1\), so \(p\ge19\). But \(X/p<2L/19<L/8<V/4\), and \(X>V\).

For \(p\equiv1\pmod8\) all odd terms are 1 or 5 modulo 8. At \(L\) after the descent, the first factor of the next excursion must be 3, by (1). That excursion must stay at \(L\), and its odd term cannot be \(X>L\) by size. If the term contains 5, the excursion is direct by the preceding paragraph, and (E3) would require \((-3/5)=1\), impossible.

For \(p\equiv3\pmod8\), mixed terms cannot occur in a level excursion. A product 1 contradicts \((-1/p)=-1\), and a product 3 contradicts \((-3/5)=-1\). Immediately after the descent, \(V\) cannot be followed by another \(V\) through \(L\) with factors 1 and either 1 or 3, by (1) modulo 8. The next odd term is therefore \(X\), with first factor 1 by size. Now \(V\equiv-X\pmod8\) forces \(V\equiv5,\ X\equiv3,\ U=5V\equiv1\pmod8\). Immediately before the descent the entering odd term is \(X\) or \(U\), with last factor 1 or 3. This gives two neighbors in \(H\) at \(2L\), impossible.

### A drop by 7

Exactly one of \(U,V\) is in the same coset of \(H\) as \(X\), since \(U/V=7\). At that end of the descent the adjacent excursion must be a mixed level excursion. Indeed its pure alternatives are \(X\) or the endpoint itself, and its incident factor is 1 or 3. A mixed level excursion is direct and has product 3 because \((-1/7)=-1\). Therefore \((-3/p)=1\) by (E3), and \((-2/p)=1\) by (E4).

From the last ascent before the descent up to the descent there are only level excursions at \(2L\). From the descent to the first ascent afterwards there are only level excursions at \(L\). Take a sufficiently late descent so both bounding ascents exist. At a level, record the incoming odd residue times its last edge factor, modulo 8. Passing through a level excursion with outer factors \(a,b\) changes this residue \(z\) to \(-abz\), by (1) at the opening dyadic center and equality of its odd terms. The upper sequence of level excursions therefore takes residue \(X\) to \(-U\). The lower sequence takes \(V\) to \(-X\).

Every level excursion in those two sequences has product 3. Indeed (E3) excludes product 1 at a 7-power or a mixed term since \((-1/7)=-1\) and \((-3/7)=1\). For \(p\equiv3\pmod8\) it is excluded at \(X\) as well since \((-3/p)=1\). For \(p\equiv1\pmod8\), a product 1 at \(X\) would take residue \(-1\) to 1. In the upper sequence, starting at 1 and multiplying by \(-3\) stays in \(\{1,5\}\), so no first such move is possible. In the lower sequence, going backwards from \(-1\) by the same multiplier stays in \(\{7,3\}\), so no last such move is possible.

Multiplying the two residue transitions would now give a power of \(-3\) equal to \(U/V=7\bmod8\), impossible.

## Three recurrent levels

Write the levels as \(M/2,M,2M\). Use the adjacent-ascent argument above, giving
\[
 M/2<X<M<Y<2M,\quad X=p^a,\quad Y=q^b,\quad
 p\ge19,\quad (-2/p)=(-3/p)=1,\quad (-2/q)=(-3/q)=-1.
\]
Every odd term in an excursion belongs to \((M/4,4M)\) by the size bounds and internal nonincrease. A strict drop therefore requires a prime below 16, hence \(q=5\). The two odd values in that drop must be \(Y,V=Y/5\), since \(5Y>4M\) and \(Y/25<M/4\). In particular \(M/4<V<2M/5\). Its ending level must be \(M/2\) and its last factor 1, by \(2V<4M/5\). Its starting level is \(M\) or \(2M\), with first factor 1 at \(M\) and either 1 or 3 at \(2M\).

As in the two-level case, a level excursion through \(V\) has no internal even centers since \(X/p<M/19<V/4\) and \(X>V\). At the lower level \(M/2\) the only pure odd possibilities are \(X,V\). At \(M\) they are \(X,Y\), and at \(2M\) only \(Y\) is possible. These statements concern level excursions. Every ascent also has outer factors 1 and uses \(X\) or \(Y\).

If \(p\equiv1\pmod8\), the same argument at \(M/2\) as for the drop by 5 applies. The next first factor must be 3, impossible at \(X\) by size and impossible at \(V\) or a mixed term by (E3). For \(p\equiv3\pmod8\) there are again no mixed level excursions, and we again obtain \(V\equiv5,\ X\equiv3,\ Y\equiv1\pmod8\).

The excursion immediately preceding the strict drop cannot be an ascent or level excursion, since all the candidate odd neighbors at its starting level \(M\) or \(2M\) lie in \(H\), and all the applicable boundary factors belong to \(H\). Hence the strict drop starts at \(M\) and is immediately preceded by a descent from \(2M\) to \(M\). This preceding descent must have a constant odd value \(A\), since every strict drop ends at \(M/2\). Let its outer factors be \(g,h\), so \(gh<8\). The odd term entering \(2M\) just before this preceding descent is necessarily \(Y\), with last factor \(e=1\) or 3. At the two dyadic centers (1) gives
\[
                      Y+eg A\equiv A+hY\equiv0\pmod8,
                 \qquad egh\equiv1\pmod8.
\]
Thus \(gh=1\) or 3. A mixed \(A\) is excluded by (E3) modulo 5 when \(gh=1\), since \((-2/5)=-1\). When \(gh=3\), it is excluded by (E3) modulo \(p\), since \((-2/p)=1\) and \((3/p)=-1\) from \(p\equiv3\pmod8\), \((-3/p)=1\). A pure \(A\in(M/2,4M)\) can only be \(X\) or \(Y\). In either case \(A+hY\not\equiv0\pmod8\), the last contradiction.

This proves that every sufficiently late excursion has constant odd terms. Its outer product is less than 16 by (E2), or less than 8 when only two levels recur. All inner factors are 1 or 3, as required. \(\square\)

## The bound 15 and three levels are both sharp for finite and local tests

Let
\[
 p=19,\quad q=317,\quad X=19^{483},\quad Y=317^{247},\quad
 M=2^{2052},\quad A=19^{241}317^{124}.
\]
Use the alternating sequence of reduced numerators and the corresponding cancellation factors
\[
 W=(M/2,X,M,Y,2X,Y,2M,A),\qquad G=(1,1,1,1,3,1,1,15).
\]
Then arbitrarily many repeats of \((W,G)\) occur on ordinary odd greedy expansions. There is also an infinite coherent profinite orbit. The result leaves ordinary integer intersection open.

The [exact arithmetic check](experiments/r3_intersection.py) verifies every strict inequality \(G_i W_{i+1}<2W_i\) and coprimality \(\gcd(W_i,G_iW_{i+1})=1\). For the backward lifts, use cyclic indices from 0 and write \(b_i,d_i\) for denominator and choice. The two convenient equations are
\[
 b_i(b_i+G_iW_{i+1})=G_iW_i b_{i+1},\qquad
 W_i d_i^2/G_i-W_{i+1}d_i=b_{i+1},\quad b_i=W_i d_i-G_iW_{i+1}.
\]
At a prime dividing \(W_i\) the second equation has a simple nonzero root for every prescribed unit \(b_{i+1}\). This yields \(b_i\equiv-G_i W_{i+1}\pmod{W_i}\) locally.

For the odd support primes, here are all residues in forward order, starting at index 0.

| Prime | \(b_0\) | \(b_1\) | \(b_2\) | \(b_3\) | \(b_4\) | \(b_5\) | \(b_6\) | \(b_7\) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 19 | 3 | 18 | 13 | 3 | 12 | 2 | 17 | 2 |
| 317 | 211 | 3 | 60 | 182 | 19 | 159 | 189 | 200 |

At every index where the source is a unit the table solves the first equation with nonzero derivative \(2b_i+G_i W_{i+1}\). Hence every prescribed next denominator in the given residue class admits a lift to the previous class by simple-root lifting. At every other index it has the required residue from the second equation. This permits backward repetition with unit denominators and choices.

At 2, begin with \(b_6\equiv-A\pmod{64}\). Put \(d=13\), \(B=(2Xd-3Y)d/3\). The relevant residues are
\[
 B^2+Y A\equiv0\pmod{32},\quad X^2+Y(2Xd-3Y)\equiv4\pmod{32},
 \quad -XY\equiv-15AX\equiv1\pmod8.
\]
At index 5 complete the square to obtain \((b_5+M)^2=M^2+Y b_6\), allowing \(b_5\equiv B\pmod{16}\) by lifting an odd root modulo 32. At 4, the second equation has odd derivative and yields \(d_4\equiv d\pmod{16}\). At 3 the equation \((b_3+X)^2=X^2+Y b_4\) has right side 4 modulo 32, hence an even square root. At 2 the second equation gives \(b_2\equiv-Y\pmod{64}\). At 1 the equation \((b_1+M/2)^2=M^2/4+X b_2\) has right side 1 modulo 8. The second equation at 0 then yields \(b_0\equiv-X\pmod{64}\). At the preceding index 7 the equation \((b_7+15M/4)^2=(15M/4)^2+15A b_0\) again has right side 1 modulo 8. Finally solve at index 6, restoring \(b_6\equiv-A\pmod{64}\). All choices and denominators are odd.

At 3 and 5, start with denominator of valuation 2. The numerator symbols are units and the edge factors have valuation at most 1. The choice therefore has exactly the valuation of the edge factor, preserving denominator valuation 2. Other primes require no restrictions. Compactness and finite-precision Chinese remaindering as in [the companion construction](R3_INTERSECTION.md#sharpness-for-local-and-finite-tests) give the two conclusions. In particular any proposed improvement from 15 to 14 or from three recurrent dyadic levels to two must distinguish a single ordinary start from a coherent family of local solutions.
