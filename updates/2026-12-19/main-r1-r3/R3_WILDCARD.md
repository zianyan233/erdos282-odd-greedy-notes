# Dyadic rigidity of every long arithmetic run

Use the positive reduced odd-greedy notation
\[
 a_i d_i=b_i+g_i a_{i+1},\qquad b_i d_i=g_i b_{i+1},\qquad g_i a_{i+1}<2a_i .
\]
Here \(b_i,d_i,g_i\) are positive odd integers and \(d_i>1\). Consider **any** run of \(L\) equal positive jumps \(a_{i+1}-a_i=J\). Then \(J\) is odd and \(g_i=1\) throughout. There is no restriction on height or on the preceding or following jumps.

**Theorem.** For every integer \(k\ge0\), at most \(O((1+\log L)2^{k/2})\) indices of the run have \(2^k\nmid d_i-1\). Moreover
\[
 \frac1L\sum_{i=0}^{L-1}v_2(d_i-1)\ \ge\ 2\log_2 L-O(1).
\]
The constants are absolute. In particular, for any fixed \(0<\epsilon<2\), all but \(o(L)\) indices satisfy both
\[
 d_i\equiv1,\qquad b_i\equiv-J\pmod {2^{\lfloor(2-\epsilon)\log_2 L\rfloor}} .
\]
This applies to arbitrarily long runs on any hypothetical unbounded trajectory with rises at most three, by [the gain theorem](CROSSING.md). In that case \(J\) is 1 or 3.

Here is a more precise statement at a turn. Suppose \(L\ge 2^{r+1}\), write \(x=a_L\) and \(h=v_2(b_L+J)\). If \(h<r-4\), there is an integer \(0\le j<2^{h+5}\) with
\[
              2^{2r-h-7}\mid x-(j+1)J .                        \tag{1}
\]
Thus ending a long run with bounded precision requires one of a bounded number of nearby numerators to be divisible by a power of two of size \(\gg_h L^2\), on choosing the largest such \(r\).

## Normalization and block estimate

Work with rationals of odd denominator, allowing \(v_2(0)=+\infty\). Write
\[
 t=a_i/J-1,\quad c_t=(b_i+J)/J,\quad U_t=t c_t.
\]
Then \(t\) increases by one at each step, \(v_2(c_t)\ge1\) even at the endpoint, and
\[
 d_i-1=c_t/(t+1),\qquad
 U_{t+1}=U_t+c_t^2 .
\]
Indeed \(a_i(d_i-1)=b_i+J\) and \(a_i(b_{i+1}+J)=(a_i+b_i)(b_i+J)\). The valuation of \(U_t\) need not be constant. It can drop when \(v_2(t)>v_2(c_t)\).

Consider a block of length \(m=2^l\) starting at \(t=mK\) with \(K\) of odd denominator. Suppose \(c_t=m Z\) with \(Z\) of odd denominator. Write \(R=U_t/m^2=KZ\), \(P=R+Z^2\). Then throughout the block after the initial step \(U/m^2\) has odd denominator, and the terminal value satisfies
\[
 \frac{U_{t+m}}{m^2}\equiv
 \begin{cases}
 P+4P^2\pmod {16}, &m\ge2,\\
 P\pmod {16}, &m=1.
 \end{cases}                                                     \tag{2}
\]
The first step gives \(U_{t+1}/m^2=P\). For \(0<j<m\), \(v_2(t+j)=v_2(j)\le l-1\). Thus each subsequent increment in the scaled \(U\) is
\[
 (m/(t+j))^2\, (U_{t+j}/m^2)^2,
\]
divisible by 4. Only \(j=m/2\) can contribute modulo 16, and its contribution equals \(4P^2\) modulo 16 because \(2K+1\) is odd.

**Lemma.** A block of length \(2^r\) starting at \(t=2^r k\), with \(k\) of odd denominator, satisfies
\[
           v_2(U_{t+2^r})\ge
           \begin{cases}2r-2& k\text{ even},\\ 2r-3& k\text{ odd}.\end{cases}       \tag{3}
\]
A second fact used below is that a block of length \(2^s\) starting at \(t=2^s k\) with \(k\) odd and \(v_2(c_t)\ge s-2\) satisfies \(v_2(U)\ge 2s-4\) throughout, with endpoint valuation at least \(2s-1\), improved to \(2s\) for \(k\equiv1\pmod4\).

First prove the second fact. If \(v_2(c_t)\ge s\), (2) suffices. Otherwise let \(h=s-v_2(c_t)\in\{1,2\}\) and split into \(2^h\) blocks of size \(m=2^{s-h}\ge2\). At their boundaries put \(R_j=U_{t+jm}/m^2\), \(Z_j=c_{t+jm}/m\), \(K_j=2^h k+j\). In particular \(Z_0\) is odd.

* For \(h=1\), (2) gives \(R_1\equiv2k Z_0+Z_0^2\equiv3\pmod4\). Thus \(Z_1=R_1/K_1\) is odd and \(R_2\equiv0\pmod4\).
* For \(h=2\), (2) gives \(R_1\equiv1\pmod8\), then \(Z_1\) odd and \(R_2\equiv2\pmod8\). Since \(K_2=4k+2\), \(Z_2\) is again odd. Thus \(R_3\equiv7\pmod8\), \(Z_3\) odd and \(R_4\equiv0\pmod8\). This proves the first endpoint bound. When \(k\equiv1\pmod4\), work modulo 16. We have \(Z_1^2\equiv9\), so \(R_2\equiv2\) or \(10\). The congruence \((2k+1)^{-2}\equiv9\pmod {16}\) gives \(Z_2^2\equiv9\) or \(1\), respectively. Hence \(R_3\equiv 11+4\equiv15\), \(Z_3^2\equiv1\), and \(R_4\equiv0\pmod {16}\).

In both cases (2) applies at every subblock, proving also the interior lower bound. To prove (3), the case \(r=0\) follows from integrality. For \(r\ge1\), put \(s=r-1\). Apply (3) inductively to the first half with quotient \(2k\) to get \(v_2(U_{t+2^s})\ge2s-2\). At the midpoint \(v_2(t+2^s)=s\), so \(v_2(c_{t+2^s})\ge s-2\). Now the second fact for the remaining half, with quotient \(2k+1\), gives (3).

## From blocks to individual indices

Suppose a block \([T,T+2^r]\) is available with \(2^r\mid T\). For \(1\le j<2^r\), write \(l=\lfloor\log_2 j\rfloor\). The first \(2^l\) steps have even quotient, so (3) gives \(v_2(U_{T+2^l})\ge 2l-2\) and hence \(v_2(c_{T+2^l})\ge l-2\). Apply the second fact of the lemma to the next \(2^l\) steps to obtain
\[
                v_2(U_{T+j})\ge 2l-4.                            \tag{4}
\]
Only the part up to \(T+j\) is needed when the block ends early. The proof of the interior estimate uses the explicit recurrence and (2), and all subblock boundaries used before the endpoint are nonsingular.

For (1), take \(T\) to be the last multiple of \(2^r\) at or before the endpoint and \(j\) the distance to the endpoint. A full block precedes \(T\), so \(v_2(U_T)\ge 2r-3\). If \(j=0\) this proves (1) directly. If \(j>0\), (4) gives \(h\ge l-4\), so \(j<2^{h+5}\). Moreover \(v_2(c_T)\le h+4\). Otherwise \(v_2(U_{T+1})\ge2(h+5)\) since \(v_2(T)\ge r\ge h+5\), and this lower bound persists through \(T+j\) since \(v_2(T+i)\le h+4\) for \(0<i\le j\). This contradicts the value of \(h\). Therefore \(v_2(T)\ge 2r-h-7\), which is exactly (1).

## Counting and mean

Partition the run of \(L\) steps into maximal aligned dyadic blocks, where aligned means the starting \(t\) is divisible by the block length. This partitions any consecutive interval of the translated integer lattice here, since the congruence classes for all lengths are compatible and split into two classes at the next scale. There are at most two maximal blocks of each length, since any aligned block whose sibling is also contained in the interval belongs to a larger block.

In a block of length \(2^r\) starting at \(T\), discard the two boundary steps \(j=0,2^r-1\) when applying (4). The remaining steps have, for \(l=\lfloor\log_2 j\rfloor\),
\[
 v_2(d_i-1)\ge 2l-4-v_2(j)-v_2(j+1).                             \tag{5}
\]
For a fixed \(l\) and integer \(m\ge1\), at most \(O(2^{l-m})\) indices in the window \(2^l\le j<2^{l+1}\) have \(v_2(j)+v_2(j+1)\ge m\). Indeed one of the two integers is odd, and there are no such indices for \(m>l+1\). Thus (5) bounds the exceptions to precision \(k\) in this window by \(O(\min(2^l,2^{k-l}))\), summing to \(O(2^{k/2})\) per block. There are \(O(1+\log L)\) blocks.

Summing (5) on one block gives a lower bound \((2r-O(1))2^r\), since the two valuations subtracted have sum \(O(2^r)\) and \(\sum_{0\le l<r}(r-l)2^l=O(2^r)\). The boundary costs are absorbed here. Summing over the partition gives \(2L\log_2 L-O(L)\) by the same geometric sum and the bound of two blocks at each length. Finally \(b_i+J=a_i(d_i-1)\) transfers the precision to the denominator.

The result controls the precision built up during a run. A preceding downward turn need only produce the initial \(c_t\), and that initial value can have very low 2-adic valuation. Thus the terminal estimate cannot simply be used at the entrance of the run to exclude the turn.

# The square-root-of-two threshold on three primes is sharp for local arguments

**Theorem.** For one fixed \(q\in\{13,53\}\), and every \(\lambda>\sqrt2\), there exist **infinitely many** numerator words of period eight with prime support exactly \(\{2,11,q\}\) and all successive ratios less than \(\lambda\), each with the following properties.

* There is a single profinite solution of every step equation with \(g_i=1\), odd denominators and choices, and reduction at every step.
* Every finite prefix of the repeated word occurs as the actual reduced numerator sequence of an odd-greedy expansion of some proper positive rational with odd denominator and no cancellations through that prefix.

The denominator realizing a prefix can depend on its length. No single ordinary integer realizing the entire word is obtained. This is a sharpness result for a criterion based on local feasibility at every prime, complementing the square-root-of-two termination theorem. It gives infinitely many instances of the integer-intersection problem with the same prime support.

## Choosing the scales

Fix \(p=11\) and put \(\alpha=\log 2/\log p,\ \beta_q=\log 2/\log q\). For at least one \(q\in\{13,53\}\), the three numbers
\[
                           1,\ \alpha,\ \beta_q
\]
are linearly independent over the rationals. Otherwise, since \(\alpha\) and each \(\beta_q\) are irrational, we could write \(\beta_q=r_q+s_q\alpha\) for both \(q\), with rational \(r_q,s_q\) and \(s_q\ne0\). Then
\[
           \alpha\log q=(\log2-r_q\log q)/s_q.
\]
All six exponentials with exponents \(xy\) for \(x\in\{1,\alpha\}\) and \(y\in\{\log11,\log13,\log53\}\) would be algebraic. Both lists are rationally independent, the second one by unique factorization. This contradicts the [six exponentials theorem, Waldschmidt, Theorem 1.12](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/dalag.pdf#page=34).

Use such a \(q\) and set \(M=\operatorname{lcm}(10,q-1)\). Take
\[
 P=2^k,\quad O=p^u,\quad Z=q^v,\qquad
 k\equiv3,\quad u\equiv v\equiv1\pmod M .
\]
There is a sequence of positive triples \(k,u,v\) tending to infinity with \(O/P\to\sqrt2\) and \(Z/P\to\sqrt2\). Indeed choose \(k=3+Mn\), \(u=1+Mm\), \(v=1+Ml\) and approximate
\[
 \big((7\alpha/2-1)/M,(7\beta_q/2-1)/M\big)
\]
by \((m-n\alpha,l-n\beta_q)\) with \(n\to\infty\). This follows from [Kronecker's theorem](https://encyclopediaofmath.org/wiki/Kronecker_theorem), or from averaging characters at \(n(\alpha,\beta_q)\). Every nonconstant character has average tending to zero by a geometric sum, which gives density on every tail by uniform trigonometric approximation.

Use the word, indexed from zero,
\[
                (A_0,\ldots,A_7)=(P,O,2P,Z,2P,O,P,Z).           \tag{6}
\]
Its largest successive ratio, with wraparound, tends to \(\sqrt2\). Choose triples far enough along this sequence that all ratios are below both \(\lambda\) and 2.

## Lifting the word at the three primes

With indices in (6) read cyclically, impose
\[
 A_i d_i=b_i+A_{i+1},\qquad b_i d_i=b_{i+1}.
\]
For a prime \(\ell\) dividing \(A_j\), a backward step from any unit \(b_{j+1}\) solves
\[
                  A_j d_j^2-A_{j+1}d_j=b_{j+1}.
\]
The equation is linear with nonzero coefficient modulo \(\ell\), so the root lifts to an \(\ell\)-adic unit. Then \(b_j=A_jd_j-A_{j+1}\) is a unit congruent to \(-A_{j+1}\) modulo the entire \(\ell\)-part of \(A_j\).

When \(\ell=2\), each remaining backward step has odd \(A_i\) and \(8\mid A_{i+1}\), and starts with \(b_{i+1}\equiv-A_{i+2}\pmod8\). Solve
\[
 (b_i+A_{i+1}/2)^2=(A_{i+1}/2)^2+A_i b_{i+1}\equiv -OZ\equiv1\pmod8.
\]
Here \(O\equiv3\) and \(Z\equiv5\) modulo 8 because both exponents are odd. A unit congruent to 1 modulo 8 has an odd 2-adic square root by successive lifting, correcting the root at precision \(2^j\) by either 0 or \(2^{j-1}\) to solve modulo \(2^{j+1}\). Both \(b_i\) and \(d_i=(b_i+A_{i+1})/A_i\) are odd. Thus we can lift backwards over arbitrarily many periods.

For \(\ell=p,q\), the indices where \(\ell\mid A_j\) have spacing four. Start at \(j+4\) with an arbitrary \(b_{j+4}\equiv-A_{j+5}\pmod\ell\). The following table gives residues for \(b_{j+1},b_{j+2},b_{j+3},b_{j+4}\) in order, with all entries nonzero.

| \(q\) | \(\ell\) | \(j\bmod8\) | Four residues |
|---:|---:|---:|:---|
| 13 | 11 | 1 | 4, 7, 9, 3 |
| 13 | 11 | 5 | 1, 10, 2, 6 |
| 13 | 13 | 3 | 6, 8, 1, 5 |
| 13 | 13 | 7 | 4, 1, 11, 10 |
| 53 | 11 | 1 | 6, 7, 2, 3 |
| 53 | 11 | 5 | 3, 10, 9, 6 |
| 53 | 53 | 3 | 1, 14, 28, 45 |
| 53 | 53 | 7 | 7, 29, 3, 37 |

Indeed (6) modulo either prime equals the word with \(P=8,O=11,Z=q\) by the exponent congruences. Direct substitution gives, at each of \(i=j+1,j+2,j+3\),
\[
 b_i(b_i+A_{i+1})\equiv A_i b_{i+1},\qquad
                    2b_i+A_{i+1}\not\equiv0\pmod\ell.
\]
The three quadratic equations therefore lift successively backwards, giving units \(b_i,d_i\), and the backward step at \(j\) described above continues the construction. In particular the table only claims a residue path. A periodic denominator is not required.

## Passing to genuine finite prefixes

At each support prime the conditions on finite prefixes give nested nonempty closed subsets of the compact product of unit groups in the coordinates \(b_i,d_i\). Nonemptiness follows by beginning the backward solve beyond the desired horizon, including an initial partial period if needed. Thus each support prime admits a single trajectory for the infinite word. At all other primes any integral \(b_0\) works, because the forward recursion only divides by units there. These choices give the profinite trajectory with reduction at every index.

For a given finite prefix, all forward expressions are rational polynomials in \(b_0\), so retaining the unit properties at the three primes is an open condition there. Choose any sufficiently large ordinary \(b_0>2A_0\) in the resulting simultaneous residue classes by the Chinese remainder theorem. All coordinates on the prefix are integral at every prime and are therefore integers. They are positive by forward recursion, odd by construction, and each remainder is reduced. Since \(0<d_i-b_i/A_i=A_{i+1}/A_i<2\), the chosen \(d_i\) is the first odd integer strictly above \(b_i/A_i\). The inverse remainder satisfies
\[
 b_{i+1}/A_{i+1}=(b_i/A_i)d_i/(d_i-b_i/A_i)>d_i
\]
as \(b_0/A_0>2\) and inductively \(b_i/A_i>2\). Thus every choice is fresh and the claimed prefix is realized.

# Classification on any three fixed primes away from 3

**Theorem.** Suppose an infinite tail is supported on \(\{2,p,q\}\) with distinct primes \(p,q\ge5\), and no sufficiently late cancellation \(g_i\) equals 3 or 7. Then all sufficiently late cancellations equal 1. After possibly interchanging \(p,q\) and rotating the starting phase, the tail of numerators repeats exactly
\[
               P,\ O,\ 2P,\ Z,\ 2P,\ O,\ P,\ Z,                 \tag{7}
\]
where
\[
  P=2^k,\quad k\ge2,\qquad
  P<O,Z<2P,\qquad
  O=p^u,\quad Z=q^v,\qquad
  p\equiv3,\ q\equiv5\pmod8,\quad u,v\ \text{odd}.
\]
The hypothesis concerns exact cancellation values. It permits 5 and every odd value at least 9. There is no restriction on rises.

Together with [the results on supports containing 3](R3_INTERSECTION.md), this implies that for **any** fixed set of at most three primes, eventual avoidance of the three cancellations \(3,7,11\) forces (7) in a hypothetical infinite trajectory. This includes eventual square cancellations. The preceding construction shows that infinitely many words of form (7) really are feasible at every prime.

## From one power of two to the next

Work beyond the exceptional cancellations. For two consecutive steps
\(a\xrightarrow{g}c\xrightarrow{h}e\), write \(F=gh\). We use
\[
        Fe<4a,\qquad a d^2+F e\equiv0\pmod{2c},                 \tag{8}
\]
where \(d\) is the first choice. The second relation follows from the two step equations by eliminating the intermediate denominator. Neighbors are coprime with opposite parities. A center divisible by 4 therefore gives \(a+F e\equiv0\pmod8\). Every odd numerator is at least 5 since it is greater than 1 and its support is contained in \(\{p,q\}\). Hence 2 can never occur, since its successor would be below 4.

At an even center other than a power of two, both odd neighbors are positive powers of the same odd prime. Indeed the center contains one of \(p,q\), and the neighbors must avoid it. The odd terms cannot increase since their ratio is below 4. Equality would force \(F=3\) by (8) modulo 4 and \(F<4\). This is excluded, so across any such center the odd terms decrease by at least a factor of 5.

Consequently there are infinitely many visits to powers of two. Take successive visits \(P,P'\) and put \(P'/P=2^d\) with \(d\) an integer. If the segment contains \(l\ge1\) internal even terms, its odd terms are all powers of a common prime \(r\in\{p,q\}\). Writing \(F_0\) for the product of cancellation factors on the very first and last edges gives
\[
                    2^d<4/(F_0 r^l).                             \tag{9}
\]
In particular \(d<0\). Otherwise the segment is a direct return \(P\to Y\to P'\) with exactly one internal odd term \(Y\). Now \(2^d<4/F\), so \(d\le1\). For \(d\in\{0,1\}\) this gives \(F<4\), forcing \(F=1\). In the next argument we only exclude the value 3 and allow even the value 7. For any direct return with \(F=1\), for each prime divisor of \(Y\), (8) says \(-2^d\) is a nonzero square modulo that prime. By the supplementary laws of quadratic reciprocity,
\[
 \begin{array}{c|c|c}
  d&\text{allowed prime factors of }Y\bmod8& Y\bmod8\\ \hline
  0&1,5&1,5\\
  1,-1&1,3&1,3
 \end{array}                                                     \tag{10}
\]
The last column follows because both sets are closed under multiplication modulo 8.

## Balancing the visits

Any two consecutive direct returns with \(d\in\{0,1\}\) have odd terms summing to zero modulo 8 by (8) at the common power of two. Thus by (10) one return has \(d=0\) and odd term 5 modulo 8. The other has \(d=\pm1\) and odd term 3 modulo 8. Since just two odd primes are available, the terms must be odd powers of distinct primes, one 5 and one 3 modulo 8. Indeed the two rows in (10) require at least one such prime each, and then each prime is excluded from the opposite row.

There is a negative \(d\) between every two increases. Otherwise the only possible intervening pattern would be \(1,0,1\). The two rising returns would have odd terms in \((P,2P)\) and \((2P,4P)\), both powers of the same prime at least 5, which is impossible. Increases must recur infinitely often since two consecutive zero returns are impossible and levels cannot decrease forever. Therefore the starting powers of two of successive increases are nonincreasing. Eventually they stabilize at some \(P\). At that point each two successive increases have exactly one negative return between them, and that return has \(d=-1\).

If this negative return were indirect, (9) would give \(F_0=1\), \(l=1\), and \(r=5\) or 7. The odd terms have ratio \(1/r\) by the same bound applied to their actual ratio. One is an even power, hence 1 modulo 8. On its outer side, across a power of two, the adjacent return is direct with \(d=0\) or 1. Thus (8) would require an odd term 7 modulo 8 there, contrary to (10). All returns are consequently direct. In particular the falling return from \(2P\) to \(P\) has factor product \(F<8\), so \(F=1,5\) or 7. Let \(A,B\) be the odd terms of the preceding and following returns respectively, and write the falling return as \(2P\xrightarrow{g} Y\xrightarrow{h}P\). Since the two neighboring returns have factor products 1,
\[
              A+gY\equiv Y+hB\equiv0\pmod8,
              \qquad A\equiv F B\pmod8.                           \tag{11}
\]
There must be a level return somewhere in the stabilized tail. Otherwise \(A,B\in\{1,3\}\bmod8\), forcing \(F=1\) since 3 is excluded. But then \(Y\in\{1,3\}\bmod8\) as well, contradicting the first congruence in (11).

Every level return touches an increase, since there is only one decrease between increases and consecutive level returns are impossible. Thus the two odd primes are \(p\equiv3,\ q\equiv5\pmod8\), and each level return has an odd power of \(q\) as its odd term. Every rise uses a power of \(p\) in \((P,2P)\). This fixes its value \(O\) across the whole tail and the exponent is odd by adjacency to a level return at least once. Now (11) has \(A,B\in\{3,5\}\bmod8\). If these residues differ then \(F=7\). If they agree then \(F=1\), so \(Y\in\{1,3\}\bmod8\) and both residues must be 5.

Under the theorem's additional exclusion of 7, every fall is therefore flanked by two level returns, and the pattern of exponents repeats \(1,0,-1,0\). Every cancellation equals 1. The falling odd term has residue 3, hence is an odd power of \(p\) lying in \((P/2,4P)\). It must equal \(O\) since the interval has endpoint ratio 8, less than \(p^2\). The other two odd terms are odd powers of \(q\) in \((P,4P)\) and \((P/2,2P)\), hence identical for the same reason. Both common values lie in \((P,2P)\) and are fixed across all subsequent periods, proving (7).

**Further consequence with just 3 excluded.** If 7 is allowed, the proof up to (11) still applies, as does the analysis following (11). Between two rising returns every fall has exactly one or two adjacent level returns. Two give the same eight-edge block as (7). One gives a six-edge block with a single cancellation equal to 7 on one of the two edges of the falling return. All other cancellations are 1. At a six-edge block, the odd term \(Y\) on the falling return lies in
\[
       (hP/2,4P/g),\qquad (g,h)=(7,1)\ \text{or}\ (1,7),
\]
and \(-14\) must be a square modulo each prime dividing \(Y\), by (8). Both types of blocks begin with the same \(P\to O\to 2P\). All level returns have the same odd term, since their two possible intervals lie in \((P/2,4P)\). This describes the remaining possibilities and does not assert existence.

## Two unconditional classes of prime supports

These conclusions make no assumption on the cancellation sequence or on rises.

**First class.** If \(p,q\ge5\) are both 1 or 3 modulo 8, any infinite tail on \(\{2,p,q\}\) must eventually repeat a two-edge block. In particular **no such tail exists if either prime is 2 modulo 3**.

In fact each odd term is 1 or 3 modulo 8. Across a dyadic center the product of factors must be 5 or 7 modulo 8, so the odd term strictly decreases. Across every other even center the odd terms are powers of one prime at least 5, hence cannot increase. Thus the odd terms eventually stabilize at \(O=r^a\), the centers are non-dyadic, and the factor product on every \(O\to E\to O\) equals 3. The congruence (8) excludes \(4\mid E\). Writing \(s\) for the other odd prime, each center has the form \(E=2s^b\) in \((O/2,2O)\), which fixes \(E\) uniquely. The two factors are fixed too, since the location of the factor 3 is specified by whether \(E<O\) or \(E>O\). Hence (8) at each center requires a nonzero square root of \(-3\) modulo the corresponding odd prime, forcing both \(r,s\equiv1\pmod3\).

**Second class.** If \(p,q\ge5\) are both 2 modulo 3, the six- or eight-edge classification above holds even if 3 is allowed in the cancellations. Thus an infinite tail requires one prime 3 and the other 5 modulo 8, and every sufficiently late cancellation is 1 or 7.

Indeed equality at a non-dyadic center would again require a square root of \(-3\) at its odd prime, impossible. At a direct level return the only alternative to product 1 is product 3, requiring a square root of \(-3\) at each prime of the odd term, again impossible. Thus the entire argument up to (11) applies. If there were no level returns, the rising returns would all have the same odd term. To see this, the first class already rules out two primes admitting \(-2\) as a square. The sole possible prime on rising returns is therefore fixed by (10), and only one of its powers lies in \((P,2P)\). Now \(A=B\) in (11) forces \(F=1\), giving the same contradiction there. With a level return present, the residue calculation in (11) forces \(F\in\{1,7\}\) even when 3 is permitted. This proves the stated extension.

There is also a restriction on the six-edge alternative. Its falling odd term \(Y\) must be mixed, and both odd support primes must be quadratic nonresidues modulo 7. In fact if \(Y\equiv3\pmod8\) were pure it would be an odd power of \(p\). It would have to equal \(O\) since both lie in \((P/2,4P)\), impossible by its two possible intervals. If \(Y\equiv5\pmod8\) were pure it would be an odd power of \(q\), hence equal to the level odd term. For \(g=7\), (11) gives \(A\equiv5\pmod8\), so that level term exceeds \(P\) while \(Y<4P/7\). For \(h=7\), (11) gives \(B\equiv5\pmod8\), so the level term is below \(2P\) while \(Y>7P/2\). This proves the mixed claim as (11) leaves only residues 3 and 5. Neither prime is 7, and \((-14/p)=(-14/q)=1\) now gives \((7/p)=1\), \((7/q)=-1\), hence \((p/7)=(q/7)=-1\) by reciprocity.

## An exact list of possible cancellation values on a fixed three-prime support

Using [the unrestricted excursion theorem](R3_EXTRA.md) one can further restrict the possible *individual* cancellations on any infinite tail supported on \(\{2,p,q\}\), \(p,q\ge5\). All sufficiently late values belong to
\[
                               \{1,3,5,7,15\}.                  \tag{12}
\]
In particular [the case with 3 in the support](R3_INTERSECTION.md) makes the complete necessary list for any three fixed primes \(\{1,3,5,7,9,11,15\}\). These are necessary conditions. Existence of an infinite ordinary trajectory realizing any of the values is open.

Only three recurrent dyadic levels need examination in (12). Use the notation of the [three-level analysis](R3_EXTRA.md#three-recurrent-levels). The levels are \(M/2,M,2M\), and every excursion has constant odd value. The lower ascent uses \(X=p^a\in(M/2,M)\) and the upper one uses \(Y=q^b\in(M,2M)\). Here \(p\ge19\), \((-2/p)=(-3/p)=1\) and \((-2/q)=(-3/q)=-1\). At every ascent both outer factors are 1, and at a level excursion their product is 1 or 3. For any level excursion through a mixed odd term the product must be 1, by (E3) at \(q\), since a mixed term cannot have internal even centers. Furthermore this requires \(p\equiv1,\ q\equiv5\pmod8\) by the square tests at the two primes.

First we claim \(X+Y\equiv0\pmod8\). Take the last lower ascent before reaching the upper level from the lower level, then consider the next excursion. It is either the upper ascent itself or a level excursion at \(M\). In the latter case its odd term lies in \((M/2,2M)\). The only pure possibilities are \(X,Y\). A repeated \(X\) would require \(X+gX\equiv0\pmod8\) with \(g=1,3\), impossible. A mixed term would have first factor 1, require \(X\equiv1\pmod8\), and itself be 1 or 5 modulo 8 by the previous paragraph. This too contradicts the congruence at \(M\). Thus the next odd term is \(Y\), and its entering factor is 1 by size, proving the claim. In particular no mixed level excursion is possible anywhere, since \(p\equiv1,\ q\equiv5\pmod8\) would contradict \(X+Y\equiv0\pmod8\).

There are no level excursions at \(2M\). The first after an ascent could only use \(Y\), impossible at their common center. Nor are there any at \(M/2\). Indeed a final one before the next ascent could not use \(X\) by the same argument. The only other pure possibility in \((M/4,M)\) is \(Y/5\) for \(q=5\). Then \(X\equiv3,\ Y\equiv5\pmod8\) by the claim, so \(Y/5\equiv1\pmod8\). The relation \(Y/5+hX\equiv0\pmod8\) is impossible for \(h=1,3\).

A descent from \(2M\) straight to \(M/2\), with common odd value \(A\) and outer factors \(g,h\), therefore satisfies
\[
                   Y+gA\equiv A+hX\equiv0\pmod8.
\]
Hence \(gh\equiv-1\pmod8\), and \(gh<16\) leaves 7 or 15. Every other excursion has outer product below 8 and all factors on internal pairs divide 3. This proves (12).

## A sharp local witness for the cancellation bound 15

**Theorem.** There is a single eight-edge word on the fixed support \(\{2,23,241\}\) with an edge of cancellation 15, such that every finite number of repetitions is attained by an actual rational start. The word itself is locally feasible forever. As in the earlier construction, the ordinary denominator realizing a finite prefix may depend on its length.

Put
\[
 M=2^{1433},\quad X=241^{181},\quad Y=23^{317},
                   \quad A=241^{35}23^{256}.
\]
Use the periodic data
\[
 \begin{aligned}
 (a_0,\ldots,a_7)&=(M/2,X,M,Y,2X,Y,2M,A),\\
 (g_0,\ldots,g_7)&=(1,1,1,3,1,1,1,15).
 \end{aligned}                                                    \tag{13}
\]
Direct integer comparison gives
\[
 587M<1000X<588M,\quad 1957M<1000Y<1958M,\quad
                         3953M<1000A<3954M .
\]
These imply the eight strict inequalities \(0<g_i a_{i+1}<2a_i\). The [exact check](experiments/r3_wildcard.py) verifies these comparisons, the size and coprimality tests, and the following residue calculations.

**Backward equations.** At a support prime we require unit coordinates \(b_i,d_i\) with \(a_i d_i=b_i+g_i a_{i+1}\) and \(b_i d_i=g_i b_{i+1}\). For a given \(b_{i+1}\) solve either
\[
 b_i(b_i+g_i a_{i+1})=g_i a_i b_{i+1}
 \quad\text{or}\quad
 a_i d_i^2-g_i a_{i+1}d_i=g_i b_{i+1}.                           \tag{14}
\]
Where the support prime divides \(a_i\), the second equation has a simple unit root modulo that prime. Lifting this root gives \(b_i=a_i d_i-g_i a_{i+1}\) with the required congruence modulo the entire prime part of \(a_i\).

**Odd support primes.** Take consecutive indices \(j,k\) at which \(\ell\mid a_j,a_k\), extending the indexing periodically. In the table below, the listed residues are \(b_{j+1},\ldots,b_k\pmod\ell\). At the last index they give \(b_k\equiv-g_k a_{k+1}\pmod\ell\). At every \(j<i<k\) the first equation of (14) holds modulo \(\ell\), with \(2b_i+g_i a_{i+1}\not\equiv0\pmod\ell\).

| \(\ell\) | \(j\) | \(k\) | Residues |
|---:|---:|---:|:---|
| 241 | 1 | 4 | 143, 181, 138 |
| 241 | 4 | 7 | 11, 233, 240 |
| 241 | 7 | 9 | 115, 32 |
| 23 | 3 | 5 | 1, 7 |
| 23 | 5 | 7 | 11, 9 |
| 23 | 7 | 11 | 19, 22, 17, 16 |

Thus for any \(b_k\) with the indicated residue, lift the first equations backwards and then use the second equation at \(j\). All intervening \(d_i\) are units by (14). This produces arbitrarily long backward paths.

**The prime 2.** At every even index \(i\) use the second equation of (14) as above. At odd indices complete the square in the first,
\[
 (b_i+g_i a_{i+1}/2)^2=(g_i a_{i+1}/2)^2+g_i a_i b_{i+1}.
\]
Here \(X,Y,A\equiv17,23,17\pmod{32}\), respectively. At phases \(7,1\) the right sides are \(-15AX,-XY\pmod8\), both 1. Hence odd roots exist.

At phase 5, after solving phase 6, \(b_6\equiv-A\pmod{32}\). The right side is \(-YA\equiv25\pmod{32}\), permitting \(b_5\equiv5\pmod{16}\) by the odd square root lift described above. At phase 4 the equation \(2X d_4^2-Yd_4=b_5\) then has the simple solution \(d_4\equiv11\pmod{16}\), with odd derivative, giving \(b_4=2X d_4-Y\). At phase 3 the right side is now
\[
                (3X)^2+3Y b_4\equiv4\pmod{32}.
\]
After division by 4 it is 1 modulo 8 and admits an odd square root. The original square root is even, hence \(b_3\) is odd. This gives odd \(b_i,d_i\) at every phase.

**Remaining primes and realization.** At \(\ell=3,5\) take \(v_\ell(b_0)=2\). Since every numerator is a unit and each \(v_\ell(g_i)\) is 0 or 1, the forward equations preserve \(v_\ell(b_i)=2\) and give \(v_\ell(d_i)=v_\ell(g_i)\). At every remaining prime all \(a_i,g_i\) are units, so integral starts remain integral. The compactness and Chinese remainder argument for (6) now applies to (13), including the open conditions at 3 and 5. Reduction of each output \(a_{i+1}/b_{i+1}\) ensures that \(g_i\) is the exact common factor cancelled. Thus the bound 15 on three fixed primes cannot be reduced by testing local feasibility, even with indefinitely repeated words.
