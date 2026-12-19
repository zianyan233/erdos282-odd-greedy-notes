# A prime support reduction and the search for an integer orbit

The symbols below are reduced numerators. An edge
\(a\xrightarrow{g}c\) uses denominator \(d\) at \(a/b\), with
\[
 ad=b+gc,\qquad b'=bd/g,\qquad gc<2a.
\]
All assertions concern the unrestricted tail of an infinite expansion. Edge factors and choices are odd, neighbors are coprime with opposite parities, and \(\gcd(a,gc)=1\). For two consecutive edges \(a\xrightarrow{g}c\xrightarrow{h}e\),
\[
 a d^2+gh e\equiv0\pmod{2c}.                                      \tag{1}
\]
Thus at even centers we have \(a+gh e\equiv0\pmod4\), also modulo 8 if \(4\mid c\). For odd prime divisors of the center, we use the square test from (1). A factor has valuation zero at any prime dividing its source, and even valuation at any prime dividing its target. Indeed \(g=\gcd(gc,b^2)\), since \(ad=b+gc\) and \(a\) is coprime to \(gc\). In particular, if both endpoints of a two-step segment are divisible by 3, then the two factors cannot have product 3. They can have product 9, in which case the second factor must be 9.

We record one consequence that will be used twice. Suppose \(X=3^a\), \(Q=q^j\), with \(q\ge7\) prime, \(j\ge1\) and \(3X/4<Q<X\). On a tail supported on \(\{2,3,q\}\), a two-step descent \(3X\to E\to X\) cannot have product 9. This would give \(9X/2<E<6X\), and \(3X+9X\not\equiv0\pmod8\) forces the center to have valuation one at 2. Under the support restriction \(\{2,3,q\}\), the coprimality of \(E\) to 3 would give a power \(E/2\) of \(q\) strictly between \(9X/4\) and \(3X\), impossible since \(Q<X<3X<qQ\).

## The branch admitting a square root of \(-2\)

**Theorem.** Suppose a tail is supported on \(\{2,3,q\}\), where \(q>3\) is prime and \((-2/q)=1\). Then
\[
                       q\equiv1\pmod3,\qquad (7/q)=1.
\]
Every sufficiently late term belongs to a concatenation of the following blocks, with the last term of one block identified with the first term of the next.
\[
 X\xrightarrow{1}2Q\xrightarrow{1}3X\xrightarrow{s}P
 \xrightarrow{t}Z\xrightarrow{u}P/2\xrightarrow{v} X.              \tag{2}
\]
Here \(X=3^a, Q=q^j\), \(3X/4<Q<X\), and \(P\) is a power of 2. They are fixed throughout the tail. The tuple \((s,t,u,v)\) is fixed as well and is either \((5,1,7,1)\) or \((1,7,1,5)\). The mixed product \(Z=3^r q^i\) with positive exponents is allowed to vary from block to block. Thus even in the residual branch, a tail with only finitely many cancellations by either 5 or 7 is impossible.

**Proof.** For \(q\equiv2\pmod3\), [the prior support theorem](repo-latest/docs/PRIME_SUPPORT.md) already excludes the tail. Thus \(q\equiv1\pmod3\) and \(q\equiv1,3\pmod8\), so \(q\ge19\). All odd terms are 1 or 3 modulo 8.

Consider consecutive odd terms \(O,O'\) across an even center \(E\) and write \(F\) for the product of their two edge factors. We have \(F O'<4O\).

* At \(4\mid E\), (1) gives \(F\equiv5,7\pmod8\), so \(O'<O\).
* At \(E=2\) we have \(O'\le3\). Equality of \(O=O'=3\) would require \(F=3\) by (1), impossible at these endpoints.
* If \(E=2\cdot3^b\) with \(b>0\), the odd terms are powers of \(q\). They cannot increase, and equality would force \(F=3\). The outgoing factor is prime to 3. The incoming factor cannot have valuation one at 3, since at a target divisible by 3 the cancellation has even 3-adic valuation, as in [the prior support theorem](repo-latest/docs/PRIME_SUPPORT.md).
* If \(E=2q^j\) with \(j>0\), both endpoints are powers of 3. Equality is again impossible. The only increase is \(X\to2Q\to3X\) with both factors 1 and \(3X/4<Q<X\).

These cases exhaust the centers since at least one odd prime must be available for the neighbors. There must be infinitely many increases. Between increases the odd terms decrease strictly. Thus the successive starting powers \(X\) of increases cannot go up, provided two increases cannot be consecutive. Consecutive increases would require two powers of \(q\) with ratio strictly between \(9/4\) and 4, which is impossible. The powers \(X\) therefore stabilize, as does the unique \(Q\) in its interval.

Consider a descent from \(3X\) to \(X\) between successive increases. All internal odd terms are mixed. Indeed, there is no power of 3 strictly between the endpoints and no power of \(q\) there either, since \(Q<X\) and \(qQ>3X\). Every odd term is thus divisible by 3. Write \(k\) for the number of odd-to-odd transitions in the descent and \(F_1,\ldots,F_k\) for the corresponding products. If \(k=1\), (1) and size give \(F_1\in\{1,5,9\}\), and the preceding observation excludes 9. If \(k\ge2\), every even center of the descent touches a mixed term and must be a pure power of 2, at least 4. Thus every \(F_i\equiv5,7\pmod8\) and \(\prod F_i<3\cdot4^k\), so \(F_i<12(4/5)^{k-1}\) and every \(F_i\) is 5 or 7. Consequently none of the connecting edge factors in either case is divisible by 3. At the odd centers, the even neighbors \(E,E'\) satisfy \(E+gh E'\equiv0\pmod3\) by (1). Multiplying over all odd centers between the two occurrences of \(2Q\) gives
\[
              \prod F_i\equiv(-1)^{k+1}\pmod3.                   \tag{3}
\]

If \(k=1\), then \(F_1<12\), \(F_1\equiv1\pmod4\), and (3) forces \(F_1=1\). By (1) the even center has valuation one at 2 and lies in \((X/2,6X)\). It must be \(2Q\), since \(X>Q\ge19\) and \(q\ge19\). The two equal neighbors \(2Q\) of \(3X\) with factors 1 contradict (1) modulo 3.

For \(k\ge2\), multiplying (1) at the even centers gives
\[
 F_i\equiv5,7\pmod8,\qquad
 \prod F_i<3\cdot4^k,\qquad \prod F_i\equiv(-1)^k3\pmod8 .
\]
In particular \(k\le4\). At \(k=4\) the size bound allows only four 5's, violating the congruence modulo 8. At \(k=3\) the possibilities are \(125,175\), respectively excluded by (3) and modulo 8. At \(k=2\) the congruence modulo 8 leaves \(F_1 F_2=35\), with one 5 and one 7.

Write the descent as \(3X\xrightarrow{s}P\xrightarrow{t}Z\xrightarrow{u}P'\xrightarrow{v}X\). The size inequalities give
\[
                        35/12< tu\,P'/P <4.
\]
Only \(tu=7\) and \(P'=P/2\) work among \(tu\in\{1,5,7,35\}\) times powers of 2. This gives precisely the two tuples in (2). For the first one \(X<P<6X/5\), for the second \(5X<P<6X\). The ratio between an element of the second interval and one of the first is strictly between 4 and 8, so at most one of the intervals contains a power of 2 and this power is unique. Finally (1) at \(Z\) requires \((-14/q)=1\), giving \((7/q)=1\). \(\square\)

## The branch without a square root of \(-2\)

**Theorem.** Suppose a tail is supported on \(\{2,3,q\}\) with \(q>3\) prime and \((-2/q)=-1\). Then \(q\equiv1\pmod3\). After discarding finitely many terms, the tail is a concatenation of six-edge blocks
\[
 X\xrightarrow{1}2Q\xrightarrow{1}3X\xrightarrow{s}P_0
 \xrightarrow{g}O\xrightarrow{h}P_1\xrightarrow{t}X.              \tag{4}
\]
Here \(X=3^a,\ Q=q^j,\ 3X/4<Q<X\) are fixed, each \(P_i\) is a power of two, and each block satisfies one of the following three alternatives. The letter \(Z\) denotes a mixed product \(3^r q^i\) with positive exponents.

| Case | \(P_1/P_0\) | \((s,t)\) | \((g,h)\) | \(O\) | Necessary condition |
| --- | --- | --- | --- | --- | --- |
| A | \(1/2\) | \((5,1)\) or \((1,5)\) | \((7,1)\) or \((1,7)\) | \(Z\) or \(13Q\) | \((-14/q)=1\) |
| B | \(1/4\) | \((1,1)\) | \((11,1)\) or \((1,11)\) | \(Z\) | \((-11/q)=1\) |
| C | \(1\) | \((1,9)\) | \((1,3)\) | \(13Q\) | \(q=13\) |

In case A, \(O=13Q\) requires \(q=13,t=5,h=7\). In case B, \(P_0\equiv1\pmod3\). The classification gives necessary conditions on each block. Whether the type can change along a trajectory remains open. The proof allows arbitrary cancellations.

**Corollary for all primes \(q>3\).** On any infinite tail supported on \(\{2,3,q\}\), after a finite prefix the successive cancellations occur in six-step blocks. Each block has a product of 35, 11 or 27, attained respectively by a pair 5 and 7, a single 11, or a pair 3 and 9. In particular every cancellation is at most 11, and every block has a nonsquare cancellation. The product 27 requires \(q=13\). Furthermore the numerator sequence always has a fixed three-step pattern \(X,2Q,3X\) recurring every six steps. The conclusion combines (2) and (4). It follows that
\[
 q\equiv1\pmod3,\qquad
 (-14/q)=1\ \ \text{or}\ \ \bigl((-2/q)=-1\ \text{and}\ (-11/q)=1\bigr).
\]
Indeed \((-14/13)=1\). In particular \(q=7\) is excluded even with arbitrary cancellations.

### Dyadic ratios

We again invoke [the prior support theorem](repo-latest/docs/PRIME_SUPPORT.md) to take \(q\equiv1\pmod3\), hence \(q\ge7\). Write \(X,Y,Z\) for odd terms of types \(3^a,q^j,3^r q^i\), with positive exponents, allowing the values to change until they are fixed below. Write \(P\) for a pure power of two. Any two odd terms of different types are separated by a \(P\), as are any two when one is mixed. Indeed any other even term contains one of the odd primes, so both neighbors must be powers of the other. Consecutive odd terms both of type \(Y\) decrease at least by a factor of \(q\). They have ratio less than 4 and equality of the terms would require the edge factor product to be 3 by (1) modulo 4. A center divisible by 3 rules this out by the source and target valuation restrictions. Otherwise the center would be a pure power of two, and (1) would force it to be 2 since \(4Y\not\equiv0\pmod8\). The next odd term would then be less than 4.

Consider a segment between successive occurrences of type \(X\), allowing internal odd terms of types \(Y,Z\). Group each \(Z\) separately and each maximal string of \(Y\)'s together, reading the subsequence of odd terms. Every group has pure dyadic boundaries \(P,P'\). The right boundary of a group is the left boundary of the next. We claim the following bounds.

1. A single \(Z\) satisfies \(P'/P\le1/2\). In fact, if the two edge factors were 1, (1) modulo 3 would make the exponent of \(P'/P\) odd, contradicting \((-2/q)=-1\) by (1) modulo \(q\). The product cannot be 3 because both factors touch \(Z\) which is divisible by 3. Thus the product is at least 5, and the dyadic ratio is strictly below \(4/5\).
2. A string of \(l\ge2\) terms of type \(Y\) satisfies \(P'/P<4/q^{l-1}\), hence \(P'/P\le1/2\). This follows from the decrease of the odd terms and the size inequalities on the outer edges.
3. A single \(Y\) satisfies \(P'/P\le1/2\) unless the product of the two factors is 1 or 3. In both exceptions we have \(P'/P\le1\), and the denominator at \(P'\) is divisible by 3. For product 3, use \(P'/P<4/3\). An edge with factor 3 requires the denominator at its source to be divisible by 3, and then the choice is also divisible by 3, so divisibility of the denominator by 3 persists. For product 1, (1) modulo \(q\) forces an even exponent of \(P'/P\), so \(P'/P<4\) gives \(P'/P\le1\). If the denominator at \(P'\) were a unit, the three denominators and both choices would be units modulo 3. Writing \(b\) for the denominator at \(P\), the identity \(Pd=b+Y\) gives \(b\equiv Y\pmod3\), so \(bd\equiv-P\pmod3\). The second step would need \(bd+P'\not\equiv0\pmod3\), contradicting \(P'\equiv P\pmod3\).

In the exception of item 3, the next odd term \(C\) is divisible by 3. Thus the next edge factor \(k\) has positive even valuation at 3. Indeed, for any prime dividing the target the cancellation is the full square of the prime part of the old denominator, as follows from \(g=\gcd(gc,b^2)\). In particular \(k\ge9\). If \(C\) is a mixed term followed by a dyadic \(P''\) with outgoing factor \(m\), then \(km\ge45\). The only smaller possibility is \(k=9,m=1\), since \(m\) is prime to 3 and hence 1 or at least 5. In this case the choice \(d\) at \(P'\) is divisible by 3, and division of the exact identity underlying (1) gives
\[
                    P'(d/3)^2+P''= C(d+e),
\]
where \(e\) is the choice at \(C\). The contradiction from item 1 applies. Therefore, in the exceptional case followed by a mixed term,
\[
                     P''/P' <4/45,\qquad P''/P'\le1/16.           \tag{5}
\]

We will also use the precise possibilities for a group of ratio \(1/2\). For a singleton, write \(g,h\) for the two incident factors. Unless it is exceptional in item 3, \(gh=5\) or 7 by the strict ratio bound \(1/2<4/(gh)\). For a longer string the odd terms must be \(Y,Y/7\), with \(q=7\), and both boundary factors must be 1. Indeed, retaining those factors \(g,h\) in item 2 gives \(1/2<4/(ghq^{l-1})\), with the actual ratio of the first to last odd terms in place of \(q^{l-1}\) if larger.

There are infinitely many terms of type \(X\). Otherwise infinitely many mixed terms force unboundedly many decreases by item 1, impossible for positive dyadics since all other group ratios are at most one. If mixed terms stop as well, the \(Y\)'s decrease forever.

### Successive powers of 3

Consider two successive occurrences \(X_0,X_1\) of type \(X\). With no internal odd terms, equality would require product 3, impossible at these endpoints. An increase is possible only in the form
\[
                  X_0\xrightarrow{1} 2Q\xrightarrow{1}3X_0,
                       \qquad 3X_0/4<Q<X_0,                       \tag{6}
\]
where \(Q\) is a positive power of \(q\). Indeed the ratio must be 3, and (1) excludes a center divisible by 4. The center 2 itself is too small.

If there are internal odd terms, write \(P_0,P_1\) for the first and last dyadics bounding the groups and \(s,t\) for the factors on \(X_0\to P_0\) and \(P_1\to X_1\). Then
\[
                   X_1/X_0< (4/st)\,P_1/P_0.                       \tag{7}
\]
If all group ratios are one, there is only the exceptional singleton in item 3 and \(t\ge9\). Otherwise at least one ratio is at most \(1/2\). Thus \(X_1/X_0<3\). For equality \(X_1=X_0\) we would need \(s=t=1\) and exactly one group of ratio \(1/2\), with no exceptional singleton by (5) and the condition on \(t\). For a singleton \(O\), its incident factors satisfy \(gh=5\) or 7. Both dyadics must be divisible by 4. Otherwise \(P_1=2,P_0=4,X_1=X_0=3\), giving \(gO<8\) and \(3+gO\equiv0\pmod8\), impossible for \(O\ge7\). Now (1) modulo 8 gives \(X_0+gO\equiv O+h X_0\equiv0\), requiring \(gh\equiv1\pmod8\), impossible. For a longer group the larger \(Y\) is at least 49, so \(P_0>49/2\), \(P_1=P_0/2\), and both are divisible by 4. Equation (1) would make both \(Y\)'s congruent to \(-X_0\) modulo 8, impossible for ratio \(1/7\). This proves strict decrease whenever groups occur.

Infinitely many increases (6) are necessary. Two cannot be consecutive among the comparisons of powers of 3, since this would require powers of \(q\) with ratio strictly between \(9/4\) and 4. Therefore the starting powers of 3 of successive increases cannot go up and eventually stabilize at \(X\). The power \(Q\) in (6) is unique. Exactly one comparison, a drop from \(3X\) to \(X\), now separates consecutive increases.

### Classifying the drop

With no intervening odd term, the two factors have product less than 12 congruent to 1 modulo 4. The product 9 is impossible by the preliminary observation. A product 5 would make the factors prime to 3, so (1) at \(3X\) and \(X\), whose outer neighbors are both \(2Q\), would require \(5\equiv1\pmod3\) as in (3). Thus the product is 1, and (1) forces an even center of valuation one at 2. The center belongs to \((X/2,6X)\), so is \(2Q\), since \(q\ge7\) and \(X>Q\ge7\). The two equal neighbors \(2Q\) of \(3X\) with factors 1 contradict (1) modulo 3.

Now suppose there are intervening odd terms. By (7),
\[
                        1\ge P_1/P_0 > st/12.                     \tag{8}
\]
Neither \(s\) nor \(t\) can equal 3 since each touches a multiple of 3. If \(st\ge9\), the ratio is one, and there is only an exceptional singleton \(Y\). Consequently \(t=9,s=1\), and \(9X/2<P_0=P_1<6X\). If both factors incident to \(Y\) are 1, (1) gives \(3X+Y\equiv Y+9X\equiv0\pmod8\), impossible. If the first is 3 and the second 1, then \(9X/4<Y<4X\), impossible since \(Q<X\) and \(qQ>4X\). In the remaining case they are 1 and 3, respectively. Thus \(27X/4<Y<12X\), giving \(Y=qQ\) and \(q=7\) or 13. The modulo 9 test below will force \(q=13\).

In the remaining cases \(st=1,5,7\). Now (5) and (8) rule out every exceptional singleton, since \(t<9\) also excludes one at the end. Therefore the ratio is at most \(1/2\), excluding \(st=7\).

#### Case A

Let \(st=5\). Then (8) forces \(P_1/P_0=1/2\) and hence exactly one group. We have \(tX<P_0<6X/s\), so both dyadics are divisible by 4. If the group has two odd terms \(Y,Y'=Y/7\), the boundary factors are 1. Thus
\[
                     tX/4<Y'<12X/(7s).
\]
For \(s=5\) this interval lies strictly between \(Q/q\) and \(Q\). For \(t=5\) it lies strictly between \(Q\) and \(qQ\). Neither can contain a power of \(q\).

For a singleton \(O\), the boundary congruences at the dyadics imply \(stgh\equiv3\pmod8\). Of \(gh=5,7\) this forces 7. The square test at \(O\) requires \((-14/q)=1\). If \(O\) is a power of \(q\), the size inequalities give
\[
                        ht X/4<O<12X/(sg).
\]
For \((s,t,g,h)=(5,1,7,1)\) or \((1,5,7,1)\) these are the two impossible intervals above. For \((5,1,1,7)\) the interval is \((7X/4,12X/5)\), again strictly between \(Q\) and \(qQ\). The remaining choice \((1,5,1,7)\) gives \(35X/4<O<12X\), requiring \(O=qQ\) with \(q=13\). This proves case A.

#### Case B

Take \(s=t=1\).

At \(3X\) and \(X\), the other neighbors are \(2Q\), so (1) gives \(P_0\equiv P_1\equiv1\pmod3\). Thus \(P_1/P_0\) has even exponent. By (8) and strict decrease of every group ratio it must equal \(1/4\). The only alternative to a single group would be two groups of ratio \(1/2\). Write \(P=P_0\). The outer edges give \(2X<P<6X\), so both dyadics are divisible by 4, and the requirement \(P\equiv1\pmod3\) makes \(P\) unique in that interval.

To exclude two groups, let \(A_i,B_i\) be the first and last odd terms of group \(i\), and \(g_i,h_i\) its boundary factors. Then \(\lambda_i=g_i h_i A_i/B_i\) equals 5 or 7 by the classification of groups of ratio \(1/2\). Equation (1) modulo 8 at the three bounding dyadics gives
\[
       3X+g_1 A_1\equiv B_1+h_1 g_2 A_2\equiv B_2+h_2 X\equiv0.
\]
Thus \(\lambda_1\lambda_2\equiv-3\pmod8\), impossible for factors 5 and 7.

If the single group has length at least two, item 2 requires \(q^{l-1}<16\), hence \(l=2\) and \(q=7\) or 13. The two \(Y\)'s must then be in ratio \(1/q\) and the group boundary factors must be 1, by the same size inequality. Equation (1) modulo 8 at the dyadics would give \(3X+qY'\equiv Y'+X\equiv0\pmod8\), so \(q\equiv3\pmod8\), impossible.

The remaining single odd term \(O\) has incident factors \(g,h\) with \(gh<16\). At the two dyadics we have \(3X+gO\equiv O+hX\equiv0\pmod8\), hence \(gh\equiv3\pmod8\), leaving \(gh=3,11\). A product 3 is impossible both for a mixed term by item 1 and for a pure power of \(q\) by the singleton exception of item 3. Thus \(gh=11\). Equation (1) at \(O\) requires \((-11/q)=1\).

Finally suppose \(O\) is a pure \(Y\). If \(h=11\) then \(11X/4<Y<12X\), so \(Y=qQ\) and \(q=7\) or 13. For both primes \(-11\) is a nonsquare. If \(g=11,h=1\), then \(X/4<Y<12X/11\). The only possible power of \(q\) there is \(Q\).

### A common test modulo 9

In the two remaining pure-power cases, let \(Y=\lambda Q\), where \(\lambda=1\) in the proposed pure case of B and \(\lambda=q\) in the case leading to C. Write the last steps as
\[
              Y\xrightarrow{e}R\xrightarrow{e^2}X\xrightarrow{1}2Q.
\]
Here \(e=1,R=P/4\) or \(e=3,R=P\). Denote the denominators at \(Y,R,X\) by \(b_Y,b_R,b_X\). The integer \(e\) divides both \(b_Y\) and \(b_R\). Put \(y=b_Y/e\) and \(r=b_R/e\). The step identities give
\[
       y(y+R)=Y r,\qquad r(r+eX)=R b_X,\qquad b_X\equiv-2Q\pmod9,
\]
using \(9\mid X\). Set \(z=r/Q\bmod9\). Then \(z^2\equiv-2R/Q\pmod9\), so \(z\) is a unit. The first equation gives \(y\equiv R\pmod3\) and \(z\equiv-1\pmod3\). Completing the square gives
\[
           ((2y+R)/Q)^2\equiv (R/Q)^2+4\lambda z
                  \equiv z(z^3+16\lambda)/4 \pmod9.
\]
Since \(z^3\equiv-1\pmod9\), the right side is divisible by 3 and hence must be zero modulo 9. This requires \(\lambda\equiv4\pmod9\). It excludes \(\lambda=1\) and leaves only \(q=13\) when \(\lambda=q\), proving the theorem. \(\square\)

## Sharpness for local and finite tests

Each of the three cancellation products 35, 11 and 27 occurs on a coherent local orbit, as checked arithmetically in [the accompanying script](experiments/r3_intersection.py). In each case, arbitrarily many consecutive copies are attained by ordinary positive rational inputs. The proof supplies no fixed integer start working for every horizon.

Use the common notation
\[
 X\xrightarrow{1}V=2Q\xrightarrow{1}C=3X\xrightarrow{1}P
   \xrightarrow{u}O\xrightarrow{h}R=P/M\xrightarrow{v}X.
\]
The exponents and residues are given below.

| \(q\) | \(X\) | \(Q\) | \(P\) | \(O\) | \(M\) | \(u,h,v\) | \(d,z,w\) |
|---|---|---|---|---|---|---|---|
| 19 | \(3^{35}\) | \(19^{13}\) | \(2^{58}\) | \(3^{30}19^2\) | 2 | 7,1,5 | 3,5,4 |
| 31 | \(3^{22}\) | \(31^7\) | \(2^{36}\) | \(3^{18}31\) | 4 | 11,1,1 | 13,6,11 |
| 13 | \(3^{7644}\) | \(13^{3274}\) | \(2^{12118}\) | \(13^{3275}\) | 1 | 1,3,9 | 3,6,7 |

All edges satisfy \(g c<2a\) and adjacent coprimality. We solve backwards at each of the primes \(2,3,q\), requiring all denominators and choices to be local units except at 3 in the last row. For an edge \(a\xrightarrow{g}c\), with prescribed next denominator \(b'\), use either form
\[
         b(b+gc)=ag b',\qquad aD^2/g-cD=b',\quad b=aD-gc,          \tag{9}
\]
where \(D\) denotes the choice. When the prime divides \(a\) and \(b^\prime\) is a unit, the second equation has a simple nonzero root modulo that prime, so lifts to a unit \(D\) and gives \(b\equiv-gc\) modulo the prime. For odd primes, every nonzero square residue lifts to a square of units by the same simple-root lifting.

* At 3 in the first two rows, the odd numerators \(X,C,O\) are all divisible by 3. Given a unit denominator at such a numerator congruent to the negative of its next numerator, solve (9) at the preceding even numerator. The needed squares modulo 3 are \(-vRV,-VP,-uPR\), all 1. Then solve back through the preceding odd numerator, restoring the prescribed residue.
* At 3 in the last row, start at \(X\) with \(b_X\equiv-2Q\pmod{3^{7644}}\). Set \(b_R=3r\) with \(r(r+3X)=R b_X\). There is a simple root \(r\equiv1094\pmod{3^9}\), since \(1094^2+2QR\equiv0\pmod{3^9}\). Next take \(b_O=3y\) with \(y(y+R)=Or\). Its discriminant \(R^2+4Or\equiv5193\pmod{3^9}\) becomes a unit congruent to 1 modulo 3 after division by 9, hence is a square. Both \(y,y+R\) are units. These equations ensure choices of valuation 1 at \(R,O\). At \(P\) take the simple root \(b_P\equiv-O\pmod3\) of \(b_P(b_P+O)=3Py\), again giving a choice of valuation 1. Solve back at \(C\) by the unit derivative in (9), then at \(V\) using \(V b_C\equiv-VP\equiv1\pmod3\), then at \(X\) by the unit derivative. These last three choices are units, and the resulting \(b_X\equiv-2Q\pmod{3^{7644}}\) permits repetition. The only denominators divisible by 3 are at \(O,R\), both coprime to 3.
* At \(q\), begin at \(O\) with \(b_O\equiv-hR\). The equation at \(P\) admits the residue \(b_P=Pz\), since \(Mz^2=-uh\pmod q\). At \(C\), the discriminant \(P^2+12XPz\) takes the respective nonzero square residues 6, 5, 1 modulo 19, 31, 13. Continue through \(V\), obtaining \(b_V\equiv-3X\). At \(X\) take \(b_X=Xw\pmod q\), since \(w^2=-3\pmod q\). At \(R\) the discriminant \((vX)^2+4vRXw\) has residues 5, 8, 1 in the same order, again nonzero squares. Solve through \(O\) to repeat. Every quadratic with unit right side in (9) gives unit factors on the left and a unit choice when the source is a unit.
* At 2 begin at \(P\) with \(b_P\equiv-uO\pmod{64}\). Put \(B=(2Qd-3X)d\). The table gives
\[
 B^2+3XuO\equiv0\pmod{32},\qquad
 Q^2+X(2Qd-3X)\equiv4\pmod{32},\qquad -hvOX\equiv1\pmod8.
\]
At \(C\), completing the square gives \((b_C+P/2)^2=P^2/4+3X b_P\). We may take \(b_C\equiv B\pmod{16}\), since an odd square root modulo 32 lifts preserving its residue modulo 16. Indeed, at level \(2^k\), \(k\ge3\), adding \(2^{k-1}\) to an odd root toggles the next bit of its square. At \(V\), solve the second equation of (9) with \(D\equiv d\pmod{16}\) by its odd derivative. We then have \((b_X+Q)^2=Q^2+X b_V\equiv4\pmod{32}\), solvable by dividing by 4 before taking an odd square root. Next solve at \(R\), giving \(b_R\equiv-vX\pmod{64}\). At \(O\), the equation is \((b_O+hR/2)^2=h^2R^2/4+hO b_R\equiv1\pmod8\). Solve at \(P\) to restore the starting congruence. All denominators and choices are odd.

In the first two rows, at each prime dividing \(uv\), take the initial denominator of valuation 2. Every source and target is a unit there, so each choice has the same valuation as its edge factor and the next denominator still has valuation 2. At every remaining prime, all sources and edge factors are units and forward integrality is automatic.

These constructions permit arbitrarily many backward repetitions. Compactness gives infinite local solutions at the support primes by nesting the closed unit conditions for finite prefixes. For any **fixed** number of repeats, all coordinates are rational polynomials in the initial denominator. The open unit and valuation conditions thus hold for sufficiently precise residue classes, one at each relevant prime. The Chinese remainder theorem yields arbitrarily large positive integers in these simultaneous classes. The denominators and choices are integral at every prime, hence ordinary integers. Every reduced numerator is coprime to its denominator. The size inequalities ensure that each choice is the first odd integer above the reciprocal remainder. Starting with denominator greater than twice the numerator guarantees the next reciprocal exceeds the previous choice, so these are distinct odd greedy prefixes.
