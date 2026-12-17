# A prime support obstruction with no size bound

**Theorem.** Fix a prime \(q\ge5\) with \(q\equiv2\pmod3\). On any infinite distinct odd greedy trajectory from an odd-denominator rational in \((0,1)\), infinitely many reduced remainder numerators have a prime factor outside \(\{2,3,q\}\). In particular this holds for \(q=5\).

There is no upper bound on the powers allowed in this statement. The proof allows arbitrary gcd cancellations, including primes outside the indicated set. This is a paper proof.

## Three elementary facts

The denominators chosen in the distinct algorithm increase, since the remainder decreases. Eventually choices are unrestricted. In fact an initial run of consecutive odd choices cannot continue indefinitely by divergence of the odd harmonic series. When a gap occurs, the preceding odd integer is unused and ineligible. Thus the choice \(n\ge5\) is unrestricted and the new remainder is less than \(2/(n(n-2))<1/n\), which ensures the same property forever.

Work in this tail and suppose, for contradiction, that all reduced numerators have the indicated support. They are at least 2, since a unit fraction with odd denominator terminates at the next step. Write an edge as
\[
 A\xrightarrow{g}B,\qquad
 A n-b=gB,\qquad b'=bn/g,
\]
where the fractions are \(A/b,B/b'\) in lowest terms, \(n\) is the chosen odd denominator, and \(g\) is the full cancellation factor. Then

1. \(g\) is odd, \(gB<2A\), \(A,B\) have opposite parity, and \(\gcd(A,gB)=1\).
2. If a prime \(p\mid B\) divides \(g\), then \(v_p(g)\) is even. Indeed \(g=\gcd(gB,bn)=\gcd(gB,b^2)\) since \(An\equiv b\pmod{gB}\) and \(A\) is a unit there. Also, if \(3\mid b\) and \(9\nmid g\), then \(3\mid b'\). In the only case needing attention, \(3\mid g\), we have \(3\nmid A\) and \(3\mid n\).
3. For two edges \(A\xrightarrow{g}B\xrightarrow{h}C\) with choices \(n,m\), elimination gives
\[
 A n^2+gh C=gB(n+m)\equiv0\pmod{2B}. \tag{1}
\]
In particular, when \(B\) is even,
\[
 A+gh C\equiv0\pmod4,
 \qquad A+gh C\equiv0\pmod8\quad\text{if }4\mid B. \tag{2}
\]
Here we used \(n^2\equiv1\pmod8\). Modulo \(q\), the class of \(-3\) is a nonsquare. A square root would give a nonidentity cube root of unity via the roots of \(T^2+T+1\), impossible since \(3\nmid q-1\).

## Excursions between pure powers of two

Use the letters \(P,X,Y\) for *types* \(2^k,3^u,q^v\), respectively, with all exponents positive. An odd numerator is an \(X\), a \(Y\), or their product. An even numerator other than a \(P\) must have one of two types, by coprimality with its odd neighbors.

* An \(R=2^k3^u\) is flanked by two \(Y\)'s.
* A \(V=2^kq^v\) is flanked by two \(X\)'s.

For \(Y\xrightarrow{g}R\xrightarrow{h}Y'\), we have \(Y'/Y\le1/q\). In fact the ratio is less than 4, so an increase is impossible. Equality of the two numerators would force \(gh=3\) by (2) and \(gh<4\). This is impossible by facts 1 and 2 at the center divisible by 3.

For \(X\xrightarrow{g}V\xrightarrow{h}X'\), we have \(X'/X\le1/3\). Equality of the numerators again requires \(gh=3\), now excluded by the endpoints divisible by 3. An increase would have ratio 3 and \(gh=1\), contrary to (1) modulo \(q\). A useful refinement is that if the ratio is \(1/3\), then \(gh<12\) and \(gh\equiv1\pmod4\). Of \(1,5,9\), the first and last are impossible by (1) modulo \(q\), since \(-1/3\) and \(-9/3\) are nonsquares there. Hence \(gh=5\) in this case.

The trajectory must visit \(P\) infinitely often. Otherwise, after the last visit all even terms have the same type \(R\) or \(V\), and the intervening odd terms decrease forever.

Between successive visits to powers of two \(P,P'\), write \(P'/P=2^d\). If the excursion has internal even terms, they are all of one type. Denote the first and last odd terms by \(O,O'\), the outermost edge factors by \(g_0,h_*\), and the number of internal even terms by \(l\ge1\). Then
\[
 2^d < \frac{4}{g_0 h_*}\frac{O'}{O}
 \le \frac{4}{g_0 h_*}
 \begin{cases}q^{-l}&(R),\\3^{-l}&(V).\end{cases} \tag{3}
\]
For type \(R\) this gives \(d\le-1\). For type \(V\), the only apparent exception to \(d\le-1\) has \(l=1\), \(O'/O=1/3\), \(g_0=h_*=1\), and \(d=0\). Write the excursion as
\[
 P\xrightarrow{1} X\xrightarrow{g} V\xrightarrow{h} X'\xrightarrow{1}P.
\]
By the refinement, \(gh=5\). At the centers \(X,X'\), formula (1) modulo 3 gives \(P+gV\equiv V+hP\equiv0\), since the products on the right of the resulting square congruences are units and a nonzero square is 1. This forces \(gh\equiv1\pmod3\), a contradiction.

We record exactly what is needed about excursions with internal even terms and \(d=-1\).

* For type \(R\), (3) forces \(q=5,l=1,O'/O=1/5,g_0=h_*=1\). The product at the internal center is less than 20 and is 3 modulo 4 by (2), since powers of 5 are 1 modulo 4. It is not divisible by 9.
* For type \(V\), (3) forces \(l=1,O'/O=1/3,g_0=h_*=1\). The internal product is 5.

In both cases no edge factor is divisible by 9.

## Direct returns

For \(P\xrightarrow{g}O\xrightarrow{h}P'\), we have \(2^d<4/(gh)\). Consequently

* If \(d=1\), then \(g=h=1\) and \(P<O<2P\). If \(-2\) is a nonsquare modulo \(q\), (1) forces \(O\) to be an \(X\).
* If \(d=0\), then \(gh=1\) or 3. The latter is impossible. If \(3\mid O\), facts 1 and 2 rule it out, and if \(q\mid O\), (1) would make \(-3\) a square modulo \(q\). With \(gh=1\), (1) modulo 3 excludes \(3\mid O\). Thus \(O\) is a \(Y\).
* If \(d=-1\), then \(gh<8\), so again neither edge factor is divisible by 9.

At the end of a return with \(d=0\), the reduced denominator is divisible by 3. To see this, suppose it were a unit modulo 3. There is no cancellation, hence both choices and all three denominators would be units. At the first edge \(P n=b+Y\) forces \(b\equiv Y\pmod3\). Hence \(b'=bn\equiv -P\pmod3\). The second edge \(Y m=b'+P\) is now impossible.

## The exponent must descend

Call the cases \(d=1,0,-1\) an increase, a level return, and a single decrease, respectively. All other returns decrease the exponent by at least two. Two level returns cannot be consecutive. Their odd centers would be powers of \(q\) in the same interval \((P/2,2P)\), hence equal since \(q\ge5\). This contradicts (2) at the intervening \(P\).

We show that between any two successive increases the total decrease is at least two. In both cases below we use that two powers of 3 cannot sum to zero modulo 8. Their residues lie in \(\{1,3\}\).

**Case 1.** Suppose \(-2\) is a nonsquare modulo \(q\). Every increase goes through an \(X\). Two consecutive increases are impossible by (2) at their common power of two, which is at least 4. If a level return occurs between two increases with total decrease at most one, then the denominator becomes divisible by 3 and remains so through the start of the next increase by fact 2. That increase has no cancellation and goes through an \(X\), contradicting reduction.

It remains to exclude the three returns
\[
 P_0\longrightarrow 2P_0\longrightarrow P_0\longrightarrow 2P_0.
\]
The two increases use the same \(X\), by uniqueness of a power of 3 in \((P_0,2P_0)\). If the single decrease uses a \(V\), its first odd term and the preceding \(X\) violate (2) at \(2P_0\). If it uses an \(R\), its two odd terms are powers of 5 differing by a factor of 5. When \(P_0\ge4\), (2) at both boundaries requires them both to be \(-X\pmod8\), which is impossible. When \(P_0=2\), the first power would be at least 25 but less than 8.

For a direct single decrease through \(O\), let its factors be \(g,h\). When \(P_0\ge4\), applying (2) at the boundaries gives \(X+gO\equiv O+hX\equiv0\pmod8\), so \(gh\equiv1\pmod8\). Since \(gh<8\), both factors equal 1. Formula (1) at \(O\) excludes \(q\mid O\), since \(-1/2\) has the square class of \(-2\). Thus \(O\) is another power of 3, a contradiction at \(2P_0\). When \(P_0=2\), \(X=3\) and \(gO<8\) with \(gO\equiv-3\pmod8\). Hence \(g=1,O=5,q=5\). The other boundary requires \(5+3h\equiv0\pmod4\), so \(h=1\) since \(h<5\). Again (1) at \(O\) is impossible.

**Case 2.** Suppose \(-2\) is a square modulo \(q\). By the standard supplementary laws for the Legendre symbol, \((-2/q)=1\) exactly for \(q\equiv1,3\pmod8\). Every odd numerator thus belongs to \(\{1,3\}\) modulo 8. At any power of two at least 4, (2) prohibits having both incident factors 1. Consecutive increases are therefore impossible, as is a level return next to an increase, since a level return needs \(P\ge4\) to accommodate \(Y\ge5\). There cannot be a level return between two increases with at most one single decrease, as it would touch an increase.

Finally, in the three-return configuration above, if \(P_0\ge4\), both outer factors of the single decrease must exceed 1. For an excursion with internal even terms both equal 1, and for a direct one their product is less than 8. Both are impossible. If \(P_0=2\), the first factor of the single decrease also equals 1 since \(g_0 O<8\) and \(O\ge3\). This contradicts (2) at 4.

Thus infinitely many increases would force the positive exponent at the starts of successive increases to decrease strictly forever. With finitely many increases it would eventually have to stay constant, also impossible. This proves the theorem. \(\square\)

## Two primes

In fact no fixed set of **two** primes can contain the prime factors of all sufficiently late numerators. Parity requires one of the primes to be 2. The case of 2 and 3 follows from the theorem. If the other prime is \(p\ge5\), the odd terms are powers of \(p\) and the even terms are powers of two. The odd terms cannot increase since their ratios are less than 4. Eventual constancy of the odd terms would force \(gh=3\) across an even center by (2) and the size bound. Such a center cannot be divisible by 4, since \(1+3\not\equiv0\pmod8\). But the center 2 would force the next odd term below 4. This is impossible.
