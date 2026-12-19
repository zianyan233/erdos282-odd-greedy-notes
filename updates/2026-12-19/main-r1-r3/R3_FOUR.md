# A uniform growth theorem on four primes, with a sharp local threshold

**Theorem.** There is an absolute \(C\) such that in every finite segment of positive reduced numerators on which the odd greedy step is unrestricted by previous choices, if

* the union of the prime supports of the numerators has size at most **four**, and
* each step satisfies \(a_{i+1}<\sqrt2\,a_i\),

then \(\max_i a_i\le C a_0\). The bound does not depend on the primes, the exponents, the cancellations or the length. One may replace the strict ratio by a weak inequality by irrationality.

In particular every infinite orbit eventually on any fixed four primes with the above growth cap has bounded numerators. The same is true if each sufficiently late edge satisfies either the ratio bound or \(a_{i+1}\le a_i+3\). More generally one can allow the ratio bound to fail at inputs below a fixed threshold. Indeed the outputs at those inputs are bounded by twice the threshold, and the theorem applies until the next such input. This proves boundedness, leaving the possibility of a bounded infinite tail.

The [construction of arbitrary walks](R3_WALKS.md#1-four-primes-suffice-for-any-walk) shows that **every larger multiplicative cap fails for the finite-segment theorem**, even on the single support \(\{2,11,13,17\}\) with no cancellation. It suffices to use only upward moves. The original [three-prime result](repo-latest/docs/THREE_PRIMES.md) needed no ratio bound beyond the step equations.

## 1. How far can the numerators move between special values?

As in [the window proof](R3_SUPPORT.md), the numerators alternate parity, adjacent terms are coprime and each edge \(A\xrightarrow{g}B\) has \(g\) odd with \(gB<2A\). Two edges around a center \(B\) satisfy
\[
                     A d^2+gh C=gB(d+e),\qquad d,e\text{ odd}.
\]
Drop a final numerator 1 if present, as it ends the positive segment and does not affect the maximum. A singleton needs no proof. Enlarge the support to \(\{2,p,q,r\}\) with distinct odd primes \(p,q,r\).

Call the following numerators special, using positive exponents and any odd support prime \(l\),
\[
                 2^k,\qquad 2l^b,\qquad l^b .
\]
We claim that any nonempty sequence of steps with **no special value in its interior** has gain bounded as follows, writing \(A,C\) for its initial and final numerators,
\[
 \frac{C}{A}<
 \begin{cases}
    2 & A,C\text{ of the same parity},\\
    \sqrt2 & A,C\text{ of opposite parity}.
 \end{cases}                                                   \tag{1}
\]
The endpoints themselves need not be special.

For one or two steps this follows from the ratio cap. Otherwise there are interior vertices of both parities. Each interior odd numerator uses at least two odd primes, and each interior even numerator uses at least 2 and one odd prime. Two adjacent interior terms therefore use complementary pairs by coprimality. The pairs are fixed throughout the interior. Write the even support as \(\{2,p\}\) and the odd support as \(\{q,r\}\), after relabeling. Each interior even term is divisible by 4, since \(2p^b\) would be special. Each endpoint has support contained in the corresponding pair, because of its interior neighbor. This argument only asserts divisibility by 4 when both interior parities occur.

Call a center clean if both adjacent factors \(g,h\) equal one. **An interior even center and an interior odd center cannot both be clean.** Take the products \(D\) of the two odd neighbors of the even center and \(F=2^f F'\) of the two even neighbors of the odd center, with \(F'\) odd. The congruence at the even center modulo 8 implies \(D\equiv-1\bmod8\). Every prime of \(F'\) divides that center, so \(-D\) is a nonzero square at each such prime by the two-step identity. Every prime of \(D\) divides the odd center and gives the analogous test on \(-F\). Thus the Jacobi symbols satisfy
\[
                  (-D/F')=(-F/D)=1 .
\]
But \((2/D)=1,\ (-1/D)=-1\), and reciprocity gives
\[
                 (F'/D)=(D/F')(-1)^{(F'-1)/2}=(-D/F').
\]
The required symbols are opposite, a contradiction. This includes \(F'=1\).

The [Lean proof](proofs/R3Reciprocity.lean) checks this obstruction as **OddGreedy.R3.Pair.no_mutual_support**. It uses the two congruences for clean centers and containment of the prime support of each neighbor product in that of the opposite center. The other parts of this note are paper arguments.

It follows that all interior centers of one parity have a factor at least three on one of their two incident edges. These edge pairs are disjoint for fixed parity. Each pair increases the numerator by a factor strictly below \(2\sqrt2/3<1\). There are at most two remaining edges for same-parity endpoints and at most one for opposite-parity endpoints. This proves (1).

## 2. A gap sufficient to prevent further growth

For a set of up to three odd primes let \(\mathcal A\) be all their positive powers. Call a dyadic \(P=2^k\) suitable if
\[
 \begin{split}
 &\mathcal A\cap[P/2,P]=\varnothing,\\
 &v,w\in\mathcal A,\quad v<\sqrt2 P<w\quad\Longrightarrow\quad w\ge2v .
 \end{split}                                                     \tag{2}
\]
The condition is local in scale. A violating pair must have \(P/\sqrt2<v<\sqrt2P<w<2\sqrt2P\). It suffices to know the powers in \([P/2,2\sqrt2P]\).

Choose a suitable \(P\ge2a_0\). By (1) the first special value, if present, is at most \(P\). Thereafter we maintain the bounds \(P\) for even special values and \(\sqrt2P\) for odd special values. In fact the first subsequent even special value over \(P\) would have to be below \(2P\) by either case of (1). No power of two lies strictly between these limits and \(2l^b\) is excluded by (2). An odd special value over \(\sqrt2P\) following an even one is impossible by (1). Following another odd one it is impossible by the second test in (2). Applying (1) to the initial, intermediate and final pieces shows that the whole segment lies below \(2\sqrt2P\), apart from harmless equal endpoints. It remains to find such a \(P\) within a bounded factor of \(a_0\).

## 3. Existence for every fixed triple

We first work with all integral powers \(l^j,\ j\in\mathbb Z\), including negative exponents, and seek a fixed integer shift \(t\) for which the normalized sets \(2^t l^\mathbb Z\) meet (2) at \(P=1\) with strict separation. Write
\[
             u_l=\max\{2^t l^j: j\in\mathbb Z,\ 2^t l^j<\sqrt2\}.
\]
It suffices that
\[
           u_l\notin[1/2,1]\quad\text{for all }l,\qquad
                     \min_l l u_l>2\max_l u_l .                   \tag{3}
\]
Indeed each preceding term is below \(\sqrt2/3<1/2\). Here is a complete list of tests with \(p<q<r\).

| Triple | Shift \(t\) or list to try | Verification |
|---|---|---|
| \(p\ge5\) | 1 | \(u_l=2/l\) |
| \(p=3,\ q\ge11\) | 2 | \(u_3=4/3,\ u_l=4/l\) for the others |
| \(3,5,r>64\) | 5 | \(32/27,\ 32/25,\ 32/r\) |
| \(3,7,r>2048\) | 10 | \(1024/729,\ 1024/2401,\ 1024/r\) |
| \(3,5,5<r\le64\) | \(5,21,35,70\) | First successful shift counts \(4,6,4,1\) |
| \(3,7,7<r\le2048\) | \(10,13,18,24\) | First successful shift counts \(107,196,1,1\) |

The [finite certificate](experiments/r3_four.py) checks the last two rows with integer comparisons and fractions. For each prime take \(w=1\) and multiply by \(l\) while \(4^t\ge2w^2\). Then \(u_l=2^t/w\). Test (3) by cross multiplication. Independently enumerate all relevant powers in the interval from §2 and check the exclusions directly. Both tests agree on every attempted shift for all 320 triples in those rows. The other rows follow by substitution.

To transfer (3) to actual levels, put \(\alpha_l=\log 2/\log l\). For any sufficiently small \(\delta>0\) depending on the fixed primes, select \(n\) with \(\|n\alpha_l\|_{\mathbb R/\mathbb Z}<\delta\) for all \(l\). If \(m_l\) is the nearest integer, then at \(P=2^{n-t}\) the normalized powers are
\[
           \frac{l^{m_l+j}}{P}
                  =\frac{l^{m_l}}{2^n} \,2^t l^j .
\]
The three prefactors can be taken arbitrarily close to 1. The inequalities in (3) and \(u_l<\sqrt2<l u_l\) are strict, so they persist for all sufficiently small \(\delta\). Restriction to positive powers only removes possible violations.

Such \(n\) occur with bounded gaps even without rational independence of the three logarithmic ratios. Cover the closure of the nonnegative orbit of \(\alpha=(\alpha_l)_l\) in the torus by finitely many open \(\delta\)-balls centered at orbit points \(m\alpha\), say \(0\le m\le T\). For every \(n_0\), some such point is within \(\delta\) of \((n_0+T)\alpha\), so \(n=n_0+T-m\) lies in \([n_0,n_0+T]\) and satisfies the requirement. This proves a bounded gap in \(k=n-t\) for each fixed triple, and for smaller sets by extending them to triples.

## 4. Uniformity in the primes

Induct on the number of odd primes, starting from the empty set. Suppose every interval \([h,h+L]\) of nonnegative integer exponents has a suitable level for any set of one fewer prime, uniformly in those primes. For a larger set drop its largest prime \(r\). Obtain suitable candidate levels for the smaller set in both \([h,h+L]\) and \([h+L+4,h+2L+4]\). Their bands \([P/2,2\sqrt2P]\) are disjoint, and the ratio of the largest to smallest endpoint of the two bands is at most \(4\sqrt2\cdot2^{2L+4}\).

If \(r\) exceeds this last number, at most one positive power of it occurs in the union of the bands, so one candidate remains suitable for the full set. Otherwise all primes are bounded and there are only finitely many sets to consider. Take the largest of their fixed gap bounds from §3 and \(2L+4\). This completes the induction up to three odd primes.

Now take \(h=\lceil\log_2(2a_0)\rceil\). The uniform gap bound gives \(P\le 4\cdot 2^L a_0\) with \(L\) absolute. Section 2 proves the theorem, for instance with \(C=12\cdot 2^L\). No small numerical value of \(L\) is claimed.

The proof uses a property of a fixed four-prime support inside the segment. Without this restriction a path can acquire new numerator primes while crossing each band, and the argument does not imply unrestricted boundedness for rises at most three.
