# Bounded rises, first crossings and counting integer denominators

## Global constraint when all rises are at most three

The proof in this section is elementary and independent of the computer search. It concerns any infinite tail with the exact reduced odd greedy steps. This tail exists for any counterexample to the upstream statement by the supplied `ready` and `tail_info` lemmas.

Write the positive fractions before each step as \(a_i/b_i\), the odd choices as \(d_i\), the cancellation as \(g_i\), and \(s_i=g_i a_{i+1}/a_i\). We use
\[
 a_i d_i=b_i+g_i a_{i+1},\qquad b_i d_i=g_i b_{i+1},
 \qquad 0<s_i<2,\quad a_i\ge2.
\]
Each pair of consecutive numerators is coprime and of opposite parity. In particular each jump is nonzero. A rise has \(g_i=1\), since \(g_i\) is odd. We also use
\[
 d_{i+1}=d_i^2/s_i-d_i+s_{i+1},
 \qquad \log d_i=\Theta(2^i).
\]
Indeed \(y_i=b_i/a_i\) satisfies \(y_{i+1}=y_i+y_i^2/s_i\), so \(y_i\) tends to infinity and \(y_{i+1}/2\ge(y_i/2)^2\) eventually. The matching upper bound follows by taking logs in \(d_{i+1}\le a_i d_i^2+2\) and using \(a_i\le a_0 2^i\).

**Theorem.** Suppose \(a_{i+1}\le a_i+3\) eventually. If the numerators are unbounded then
\[
 \limsup_{a_t\to\infty}\frac{g_t}{a_t^{2/3}}\ge (9/2)^{1/3},
 \qquad
 \liminf_{a_t\to\infty}\frac{a_{t+1}}{a_t^{1/3}}\le \frac2{(9/2)^{1/3}} .
\]
In particular a lower bound \(a_{i+1}\ge (2/(9/2)^{1/3}+\epsilon)a_i^{1/3}\) on a tail for any fixed \(\epsilon>0\) suffices for boundedness under rises of at most three. The multiplicative drops allowed by this hypothesis can tend to infinity.

**Valuation cost.** Fix an odd prime \(p\), and let \(u=v_p(b_i),v=v_p(d_i),w=v_p(g_i)\). If \(u\ne v\), then \(w=\min(u,v)\) and \(v_p(b_{i+1})=\max(u,v)\). For \(u>0\) this follows from coprimality with \(a_i\) and the two step identities, using that the new numerator and denominator are coprime. For \(u=0<v\), the defect is a unit. When \(u=v>0\), both the defect and \(b_i d_i\) are divisible by \(p^u\), so \(w\ge u\) by reducedness. Consequently a drop from exponent \(u>0\) requires \(v=u\) and \(w>u\). Erasing the prime completely costs \(w=2u\).

**Two prime barrier.** Suppose \(3<p<q\) are primes in some \(b_n\), and \(a_n<p-2\). There is a number \(h\) with \(a_n<h\le pq\) such that the numerators cannot first reach or exceed \(h\) while both primes persist. In fact choose \(X\bmod 3pq\) with
\[
 X\equiv0\pmod p,\qquad X\equiv-1\pmod q,\qquad X\equiv1\pmod3.
\]
Among the three distinct residues \(0,X,2X\) on a circle of length \(3pq\), some forward spacing is at most \(pq\). Thus \(x=dX\bmod 3pq\) lies in \([1,pq]\) for some \(d\in\{1,-1,2,-2\}\). The numbers \(x,x+d\) are multiples of \(p,q\), respectively. Put \(h=\min(x,x+d)\), so \(h\ge p-2\). When \(|d|=1\), the first two of \(h,h+1,h+2\) contain the prime multiples, and the last is divisible by three. When \(|d|=2\), the outside two contain the prime multiples and the middle is divisible by three. A first crossing with both primes present must therefore land on the remaining multiple of three. It cannot do so by a jump of three, by coprimality with its predecessor. A jump of one would start on a forbidden prime multiple. This proves the claim.

**Proof of the theorem.** Assume to the contrary that the numerators are unbounded and, for a fixed \(1<C<(9/2)^{1/3}\), we have \(g_i\le C a_i^{2/3}\) whenever \(a_i\) is sufficiently large. Shift the indices so the rise bound holds throughout. Set \(D=C^{3/2}\). A loss of exponent at a large prime \(p\) costs at least \(g_i\ge p^2\), hence \(a_i\ge p^3/D\). In particular all uses of the assumed cancellation bound at such losses are justified, because \(a_i>g_i\).

**A uniform count of exceptional choices.** For any horizon \(n\) and any large \(Y>4+\max_{0\le i\le n} a_i\), list in increasing order the distinct primes
\(p_1<\cdots<p_m\) greater than \(Y\) dividing any of \(d_0,\ldots,d_{n-1}\). Each appears in exactly one of these choices and survives in \(b_n\) with its original exponent, since \(g_i<a_i<Y\). More generally, for any prime \(r\), at most one of those choices can contain a power of \(r\) exceeding \(Y\). Indeed if \(v_r(d_i)>\log_r Y\), its exponent exceeds \(v_r(g_i)\) and hence also \(v_r(b_i)\). The valuation cost gives \(v_r(b_{i+1})=v_r(d_i)\). This exponent then persists through the horizon, ruling out another such appearance.

The elementary estimate \(\pi(Y)=o(Y)\) follows by sieving the integers by a fixed finite set of primes and then increasing that set. The surviving proportion \(\prod_{p\le z}(1-1/p)\) tends to zero because its reciprocal exceeds \(\sum_{j\le z}1/j\). Except at \(\pi(Y)\) indices, the part of \(d_i\) supported on primes at most \(Y\) has log at most \(Y\log Y\). For \(i\ge c_0\log Y\) with fixed sufficiently large \(c_0\), the lower bound \(\log d_i\gg2^i\) exceeds that quantity. Hence
\[
 m\ge n-O(\pi(Y)+\log Y).
\]

For adjacent listed primes \(p<q\), apply the two prime barrier starting at \(n\). By unboundedness there is a first crossing, and before that crossing some exponent of these primes must drop. At the first such step \(t\ge n\), we have
\[
 p^2\le g_t\le C(pq)^{2/3}.
\]
Thus \(q\ge p^2/D\). For \(Y\) large, \(q^2>C(pq)^{2/3}\), so the first drop is at \(p\). If \(p^2\mid b_n\) then \(g_t\ge p^3\) and \(q\ge p^{7/2}/D\).

The shifted logs \(L_j=\log p_j-\log D\) therefore satisfy \(L_{j+1}\ge2L_j\), strengthened to \(L_{j+1}\ge3L_j\) whenever \(p_j^2\mid b_n\). On the other hand \(L_m=O(2^n)\) by the upper bound on \(d_i\). With \(E\) counting the squared entries other than the last, this gives
\[
 2^{m-1}(3/2)^E\le O(2^n),
 \qquad m\le n+O(1),\qquad E=O(\pi(Y)+\log Y)
\]
when \(m\ge1\). The empty list already forces \(n=O(\pi(Y)+\log Y)\). Consequently all but \(O(\pi(Y)+\log Y)\) choices contain precisely one prime above \(Y\), to exponent one, with the remaining factor of log at most \(Y\log Y\). Call these indices regular. The implicit constants are independent of the horizon. This uniformity is needed when \(n\) is much larger than \(Y\).

**Obtaining two separated barriers.** Now take \(Y=a_0+3n+5\) with \(n\) large. Write \(R\) for the number of rises in the first \(n\) steps. Then \(R\ge(n-a_0)/4\) and the total downward variation is at most \(3R+a_0\). Every small prime dividing a rising choice is newly present in \(b_{i+1}\), since \(g_i=1\). Charge this arrival to the next complete disappearance of that prime up to the horizon, or to its presence in \(b_n\) if there is none. Different arrivals of the same prime have different charges. At most \(\pi(Y)\) charges remain at the horizon. If a step erases \(r\ge1\) distinct primes then \(g\ge9^r\), so the downward variation exceeds \(g-2\ge7r\) by \(ga'<2a\) and \(a'\ge2\). Hence at most \((3R+a_0)/7+o(n)\) rises have small prime factors.

There are thus at least two rises at indices \(i\in[\sqrt n,n-2]\) such that \(i,i+1\) are regular and \(P=d_i\) is prime. For each, take \(Q\) to be the large prime in \(d_{i+1}\). Then \(Q>P\) since \(d_{i+1}>P^2/2-P\) and the remaining factor has log at most \(Y\log Y=o(\log P)\). Also \(Q\le d_{i+1}<P^2\), since \(s_i>1\).

Apply the two prime barrier at time \(n\) to each pair \(P,Q\). Write \(H=P^3\) and \(t\) for the first loss of exponent of either prime after time \(n\), meaning the step from \(b_t\) to \(b_{t+1}\). The first loss is at \(P\), by the same estimates as above. We have
\[
 a_j<H\quad(0\le j\le t),\qquad
 a_t\ge H/D,\qquad P\mid d_t .
 \tag{1}
\]
Indeed \(a_j\) is below the barrier \(h\le PQ<H\) from time \(n\) until the loss, while the earlier numerators are below \(Y\).

Choose and fix \(\eta\) with \(\max(2/5,2D/9)<\eta<1/D\), possible since \(D^2<9/2\). Let \([s,t]\) be the last consecutive stretch through \(t\) with all numerators above \(\eta H\). Its length in steps is at least \(((1/D-\eta)H-3)/3\), since \(a_s\le\eta H+3\) and the rises are at most three. Use subscripts 1 and 2 for the two pairs ordered by their indices. We have \(H_2/H_1\to\infty\) by the choice recurrence. Thus \(s_2>t_1\) by (1). Moreover \(\log H_2=O(2^n)=o(H_1)\) since \(\log P_1\gg 2^{\sqrt n}\).

Apply the one-appearance observation at horizon \(t_2+1\) with cutoff \(4H_2\). At most one choice through \(d_{t_2}\) contains a power of three exceeding \(4H_2\). The intervals \([s_1,t_1],[s_2,t_2]\) are disjoint. Select one, denoted again by \([s,t]\) with its associated \(H\), in which every choice has its power of three at most \(4H_2\). This avoids any assumption about losing or acquiring powers of three at a step with \(g=3\).

**Forcing the denominator to be divisible by three.** For \(s\le j<t\) we have \(g_j<2/\eta<5\). Thus no denominator prime disappears completely on these steps. In particular \(P\mid b_j\) through \(t\) by construction. By the Chinese remainder theorem choose
\[
 L=\tfrac12(\eta+1/D)H+O(P),\qquad
 L\equiv0\pmod P,\qquad L\equiv1\pmod3,\qquad L\equiv2\pmod5 .
\]
There is a first crossing of \(L\) within this interval, say \(a_i<L\le a_{i+1}\). Both \(i-s\) and \(t-i\) are \(\gg H\) because rises are at most three. The crossing cannot land on \(L\) since \(P\mid b_{i+1}\). Nor can it be \(L-1\to L+2\), by coprimality modulo three. It must be \(L-2\to L+1\). The preceding jump \(u=a_i-a_{i-1}\) is in \(\{-1,1,3\}\), since \(a_{i-1}<L\). Both steps have cancellation one. For the possible downward step this follows from \(3(L-2)>2(L-1)\).

For any two steps with cancellation one, writing \(v=a_{i+1}-a_i\), we have
\[
 u d_{i-1}^2\equiv v\pmod {2a_i}.
\]
Indeed \(b_i=a_i(d_{i-1}^2-d_{i-1})-u d_{i-1}^2\) and \(b_i+v=a_i(d_i-1)\). Here \(5\mid a_i\) and \(v=3\), so \(u=3\) since neither \(3\) nor \(-3\) is a square modulo five. In two consecutive rises by three, the denominator becomes divisible by three. Modulo three the numerator stays a fixed unit \(a\) and the denominator evolves by \(b\mapsto b(1+b/a)\). Both nonzero residues reach zero within two steps. We therefore have \(3\mid b_j\) for all \(i+1\le j\le t\).

**One prime choice after this crossing.** Apply the uniform count at horizon \(t\) with cutoff \(4H\). The number of irregular choices is \(o(H)\). Between \(i+1\) and \(t\) there are \(\gg H\) rises by the net increase. Since no prime disappears completely there, at most \(\pi(4H)=o(H)\) rises can introduce any prime up to \(4H\). A regular rise among the others gives a prime choice \(d_k\) with \(i+1\le k<t\).

**Propagation.** We prove that if \(k<j\le t\) and \(d_{j-1}=p\) is prime, then \(d_j\) is prime too. We have \(j\gg H\) from the rise bound and \(a_{j-1}>\eta H\), so \(\log p\gg2^j\), uniformly over this argument. In particular \(p\) exceeds all relevant numerators. Since \(s_{j-1}>\eta\),
\[
 p^2/2-p<d_j<p^2/\eta.
 \tag{2}
\]

For each prime power \(r^e\) exactly dividing \(d_j\), with \(r>3\) and \(r^e>(4H)^2\), assign
\[
 W(r)=\tfrac12(e+1)\log r.
\]
All these exponents occur unchanged in \(b_{j+1}\) since \(g_j<H\). Also \(p\) occurs in \(b_{j+1}\) to exponent one, separately from these primes, by the same valuation argument. Assign it \(W(p)=\log p\). This use of \(b_{j+1}\) is valid even when \(j=t\), since \(a_{t+1}\le H+3\).

For two of these primes \(r,l\) with \(W(r)\le W(l)\), construct a barrier by taking \(h>a_{j+1}\) minimal with
\(h\equiv1\pmod3,\ h\equiv0\pmod r,\ h+1\equiv0\pmod l\).
Then \(h\le a_{j+1}+3rl\), and the same first crossing argument requires an exponent drop at a numerator below \(h\). The cost of the first drop is at least \(\exp(2W(r))\), since neither starting exponent has decreased. Its numerator therefore tends to infinity, and the assumed bound implies
\[
 \exp(3W(r))\le D(H+3+3rl).
\]
As \(W(r)>\log(4H)\), the additive \(D(H+3)\) is at most half the left side. Taking \(K=\log(6D)\) gives
\[
 3W(r)\le\log r+\log l+K,\qquad
 W(l)\ge2W(r)-K,\qquad
 \log r^e\le W(l)-W(r)+K .
 \tag{3}
\]
The last inequality follows from \(\log r^e=2W(r)-\log r\) and \(\log l\le W(l)\).

If no weight were above \(\log p\), the last inequalities of (3) would telescope in increasing weight order ending at \(p\). The sum of logs of retained powers from \(d_j\) would be at most \(\log p+O(j)\), because \(W-K\) at least doubles and \(\log p=O(2^j)\). All omitted powers contribute at most
\[
 (4H)^2\log ((4H)^2)+\log(4H_2)=o(\log p).
\]
Here the separate term covers the prime three, using the selected interval. This would contradict (2).

There is therefore a weight \(W(r)>\log p\), and (3) gives \(W(r)\ge2\log p-K\). Its exponent must be one, since \(e\ge2\) would give \(W(r)\le\tfrac34\log d_j\le\tfrac32\log p+O(1)\). Now \(r>p>a_{j+1}+2\), so the sharper two prime barrier at most \(pr\) gives \(r\ge p^2/D\).

The odd quotient \(d_j/r\) is less than \(D/\eta<9/2\) by (2), so it is one or three. If it is three and \(j<t\), then \(3\mid b_j\) and \(3\mid d_j\) give \(3\mid g_j\), hence \(g_j=3\). Also
\[
 3p^2/D\le d_j<p^2/s_{j-1}
 \quad\Longrightarrow\quad
 a_j\le s_{j-1}a_{j-1}<DH/3 .
\]
It follows that \(a_{j+1}<2DH/9<\eta H\), contrary to the choice of interval. If \(j=t\), the quotient three would give \(P\mid3r\), impossible as \(r>p>P\) and \(P>3\). This proves \(d_j=r\) in every case.

Propagating from \(d_k\) forces \(d_t\) prime. This is impossible since \(P\mid d_t\) by (1), but \(\log d_t\gg2^t\) and \(t\gg H=P^3\). This proves the limsup assertion. The liminf follows from \(g_t a_{t+1}<2a_t\).

## Counting ordinary denominators through transient steps

Keep \(2\le a_i\le31\) for \(0\le i\le N\). We count ordinary integers \(1\le b_0\le X\) satisfying the reduced odd greedy step identities throughout this segment, for any fixed \(a_0\). The result applies after previously used denominators cease affecting the minimum. Define
\[
 \delta=\frac{\log 2}{\log 13}.
\]

**Theorem (finite computer-assisted part).** Uniformly in \(X\ge1,N\ge0\), the count is
\[
 O\left(X^\delta+X(2/13)^{N/4}\right).
 \tag{4}
\]
The implicit constant is absolute and can be large. In particular, the count of seeds that survive forever in this range is \(O(X^\delta)\). This leaves open whether even one such seed exists.

**Input on symbols.** Use the finite symbolic exclusion in `experiments/symbol_graph.py` at \(B=31\). After discarding 152 initial edges and 78 final edges, every remaining edge follows the cyclic word \((8,11,16,13,16,11,8,13)\) with \(g=1\). After at most three more initial edges, start at phase 0 or 4 (numbered from 0). Write \(\ell\le155\) for the resulting prefix length. Bounded small \(N\) is absorbed in the constant in (4).

**Counting inside the cycle.** Each group of four steps from phase 0 or 4 has exactly two source residues modulo 13 passing its local checks. To reproduce this, for \((a_0,a_1,a_2,a_3,a_4)=(8,11,16,13,16)\) or \((16,11,8,13,8)\), propagate \(x=b_0\) by \(b_{i+1}=b_i(b_i+a_{i+1})/a_i\) over \(\mathbb F_{13}\) for \(i=0,1,2\). Impose \(b_3\equiv-a_4\). The respective solutions are \(x\in\{4,11\}\) and \(x\in\{6,9\}\). For each solution all four factors \(2b_i+a_{i+1}\) are nonzero modulo 13. On each chosen residue ball the four-step map multiplies 13-adic distances by 13, by the exact quadratic secant identity. The image is all of \(\mathbb Z_{13}\) since the map after parameterizing that ball preserves distances, hence induces bijections on all finite quotients. Thus \(k\) groups permit \(2^k\) source classes modulo \(13^k\), and in a given source class of depth \(l\) at most \(2^k\) classes of depth \(l+k\) survive forever.

**Controlling critical points in the transient segment.** Let \(v=v_{13}\), \(r=gc\), and \(f(x)=x(x+r)/(ag)\) on an edge \(a\to c\). Then \(v(ag)\le1\) since \(a\le31\), \(g<a\), and \(\gcd(a,g)=1\). Its critical point is \(z=-r/2\). The script `experiments/theory_graph.py` proves the finite assertion
\[
 \text{45 consecutive edges in the range starting at }b
 \quad\Longrightarrow\quad v(2b+r)\le3.
 \tag{5}
\]
Here the starting symbol is arbitrary. The search starts that symbol at \(z\bmod13^8\), independently of the full sets of possible denominator residues at the other moduli. Each following edge uses exactly the current 13-adic residue, dividing the modulus by 13 if \(13\mid ag\). It rejects if \(13\mid a\) and \(b+r\not\equiv0\pmod{13}\), if the output is nonintegral at 13, or if \(13\mid c\) and the output fails to be a unit. If \(13\mid g\) then \(13\nmid a\), and only integrality of the quadratic output and the new unit test are needed for this one-sided sieve. This handles \(g=13\) as well. At the other moduli, `advance` propagates necessary conditions independently, so discarding correlations only enlarges the search.

At \(B=31\) the search visits 181879 nodes including roots. Every retained path has at most 44 edges and total loss \(\sum v(ag)\le6\). To justify the use of just the critical point, suppose \(v(2b+r)\ge4\). Then \(v(b-z)\ge4\) and
\[
 f(b)-f(z)=(b-z)^2/(ag).
\]
The first tests at 13 agree, and the outputs agree to precision at least \(8-v(ag)\). Each later edge loses at most \(v(ag)\) digits by the secant identity at integral points. Even a proposed next edge beyond a retained path leaves at least one digit, enough for all tests. Consequently the search would retain 45 edges. This proves (5).

**Pullback proof.** Fix the at most 155 initial symbols. There are only finitely many such lists. Partition the possible \(b_0\) by residues modulo \(13^{\ell+4}\). Two candidates in the same residue remain congruent modulo \(13^4\) throughout this prefix. For \(N\ge200\), (5) applies at each prefix position. Thus
\[
 v(b_\ell-b'_\ell)=v(b_0-b'_0)+\sigma,\qquad
 \sigma=\sum_{i<\ell}(v(2b_i+r_i)-v(a_i g_i)),\quad
 -\ell\le \sigma\le3\ell .
\]
Indeed the secant numerator \(b_i+b'_i+r_i\) has exactly the same valuation as \(2b_i+r_i\). Each output class modulo \(13^k\) therefore pulls back to at most \(13^{3\ell}\) input classes modulo \(13^k\) in each fixed part of the partition.

For any \(k\le\lfloor (N-\ell-78)/4\rfloor\), the count is consequently \(O(2^k(1+X/13^k))\). Take the minimum of the available number of groups and \(\lfloor\log_{13} X\rfloor\). This proves (4), increasing the constant for \(N<234\) as needed.

### Arbitrary fixed initial polynomial, infinite survival

The exponent \(\delta\) for infinite survival also persists before **any** fixed nonconstant polynomial \(F\in\mathbb Q[T]\), without excluding its critical points by computation. More precisely, let \(S\subseteq\mathbb Z_{13}\) have at most \(C 2^k\) occupied residue classes of depth \(l+k\) inside each class of depth \(l\), for all \(k,l\ge0\). Then
\[
 \#\{1\le u\le X:\ F(u)\in S\}=O_{C,F}(X^\delta).
\]

To prove this, away from critical points each sufficiently small ball has constant valuation shift under \(F\), by factoring \(F(x)-F(y)\) and using continuity of the secant polynomial. Near a critical point \(z\in\mathbb Z_{13}\), expand
\[
 F(z+h)=F(z)+c_e h^e+\cdots,\qquad c_e\ne0,\quad e\ge2.
\]
Split the shells \(v(h)=j\) for all sufficiently large \(j\) into a fixed number of balls of depth \(j+D\), where \(D>v(e)\). For two distinct points in the same ball the secant valuation is exactly
\[
 \lambda_j=v(e c_e)+(e-1)j .
\]
In fact the quotient \((h^e-h'^e)/(h-h')\) divided by \(h^{e-1}\) is congruent to \(e\) modulo \(13^D\), and all higher Taylor terms have larger valuation for sufficiently large \(j\). Choose these shells small enough that \(j+D+\lambda_j\ge0\). The remaining compact region is covered by finitely many ordinary balls with fixed valuation shifts and nonnegative output depths.

A ball of depth \(d\) and valuation shift \(\lambda\) contributing at all has its image in a ball of depth \(d+\lambda\). Its contributing inputs occupy at most \(C 2^k\) classes of depth \(d+k\). For \(d\le\lfloor\log_{13} X\rfloor\) take \(k=\lfloor\log_{13} X\rfloor-d\), giving \(O_C((X/13^d)^\delta)\) integers. Sum the geometric series over shells. All deeper shells around one critical point fit into a single ball of depth \(\lfloor\log_{13} X\rfloor-D\) and hence contribute \(O_F(1)\) integers, increasing constants when \(X\) is small. This proves the claim.

For example, fix the original numerator and a fixed time after which all numerators of an infinite positive orbit stay at most 31. There are \(O(X^\delta)\) possible original denominators up to \(X\), with a constant depending on this numerator and time. Indeed sufficiently large original denominators ensure eligibility of all future choices from the outset, since \(b_0/a_0>2\) and \(y_{i+1}=y_i+y_i^2/s_i>d_i\) persist. Up to the fixed time and then the bounded transient, there are only finitely many possible symbol sequences by \(a_{i+1}<2a_i\). Each gives a nonconstant rational polynomial in the original denominator, to which the shell estimate applies with \(S\) the infinite four-step survivor set. This estimate does not provide uniform control for unbounded entrance times.
