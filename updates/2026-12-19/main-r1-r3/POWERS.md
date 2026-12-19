# Prime exponents on individual labels and on the two factors of phase one

Assume a positive infinite reduced tail with odd choices \(d_i\), numerator \(a_i>1\), denominator \(b_i\), and \(r_i=g_i a_{i+1}=a_i d_i-b_i<2a_i\). Logs are natural. For \(m\ge2\) put
\[
 W_m(D)=\sum_{p:\ m\nmid v_p(D)}\log p .
\]
For example \(W_2\) is the log of the product of the primes to odd exponent. A positive integer \(D>1\) is a perfect power with exponent at least two precisely when the gcd of its nonzero prime exponents exceeds one.

## 1. Two independent nonsquares on the eight-cycle

Take the periodic tail \(A=(8,11,16,13,16,11,8,13)\), with \(g=1\). Throughout this section the indices denoting phases are cyclic. The standing assumption is **legality at every step**, including all future steps. Every label is coprime to every other label and to the initial denominator. Indeed the denominator accumulates all labels and the reduced step with \(g=1\) forces \((b_i,d_i)=1\). No label or denominator can contain 2, 11 or 13, since each such prime recurs in a numerator.

By [the local data of Round 1](repo-latest/docs/THEORY_REPORT.md#6-exact-local-inverse-trees-and-periodicity), the denominators at odd phases are \(1,7\bmod 8\). At phases 0, 2, 4, 6 they are \(5,3,5,3\bmod8\), respectively. This follows by applying \(b\mapsto b(b+A_{j+1})/A_j\) at odd phases, and \(b_0\equiv13\bmod16\) initially. Thus every \(d_i=b_{i+1}/b_i\) is 3 or 5 modulo 8. In particular it has a prime 3 or 5 modulo 8 to odd exponent.

Focus on phase 1 of the next period. In the preceding period let \(x,y,z\) be the phase 2, 4, 7 denominators, and let \(w=(z+8)/13\) be its last label. We have \(x,y\mid z\). The local data at 11 give
\[
 x\equiv4,5,\quad y\equiv9,\quad z\equiv6,10\pmod{11}.
\]
Indeed the phase 6 inputs \(1,3,6,8\) give \(z=6,10\bmod11\), and the critical class 10 at phase 6 is disallowed by its next block.

Use the [quadratic split in Round 2](repo-latest/docs/R2_ADELIC.md), writing \(D\) for the following phase-1 label. Then
\[
 M=z^2-5z+104,\qquad L=z^2+21z+208,\qquad ML=13^2\cdot8\cdot11\,D .
\]
The two residues for \(z\) always place the 11 in \(M\). Both factors contain one 13 since \(z\equiv-8\bmod13\), and their 2-valuations are 1 and 2 in some order. The split therefore has just two forms
\[
 (M,L)=(286u,52v)\quad\text{or}\quad(572u,26v),\qquad uv=D .
\]
After one earlier traversal from phase 7, \(u,v\) are coprime. Indeed a common prime would divide \(2z+8\) and divide \(M(-4)=140\). At 5 and 7 the period starting in phase 7 omits \(-4\) in its entire image. [The small finite check](experiments/split.py) verifies all these modular data.

**Claim.** Each of \(u,v\) is a nonsquare in both cases. The table shows the forced congruence if the factor is \(k^2\), and the Jacobi symbol of its right hand side.

| Multipliers of \(u,v\) | Factor | Congruence | Jacobi symbol |
|---|---|---|---|
| \(286,52\) | \(u\) | \((11k)^2\equiv44\bmod x\) | \((44/x)=-1\) |
| \(286,52\) | \(v\) | \(k^2\equiv2\bmod w\) | \((2/w)=-1\) |
| \(572,26\) | \(u\) | \((11k)^2\equiv22\bmod y\) | \((22/y)=-1\) |
| \(572,26\) | \(v\) | \(k^2\equiv8\bmod y\) | \((8/y)=-1\) |

For the first, third and fourth rows reduce \(M,L\) at \(z=0\), and for the second reduce \(L\) at \(z=-8\). All cancellations of 2 and 13 are legal. The signs follow from \(x=15,27\bmod44\), \(y=53\bmod88\) and \(w=3,5\bmod8\). A square cannot give the indicated negative symbol. [Split.lean](proofs/Split.lean) checks these implications under the displayed local hypotheses.

Hence every sufficiently late period gives **nine pairwise coprime nonsquares**, the seven other labels and the two factors of \(D\). There are at least nine different fresh primes to odd exponent, with no prime reused between periods. The next sections strengthen the power statement beyond squares.

## 2. Higher powers on arbitrary trajectories

Here \(i\) counts single steps on the fresh tail. We use [Bérczes, Evertse and Győry, Theorems 2.1–2.3](https://arxiv.org/pdf/1301.7168#page=4) over the rationals at the infinite place only. For a squarefree integral polynomial \(f\) of degree \(q\ge2\), \(f(x)=B y^m\) with \(x>1,\ B,y\ge1\) integers, set \(h=\log\max(1,B,\|f\|_\infty)\), where the norm takes the largest absolute coefficient. For \(m\ge3\) the first theorem gives
\[
 \log\log x\le 14m^3 q^3\log(6q)+8m^2 q^3 h. \tag{P1}
\]
For \(m=2,\ q\ge3\), use (15) in [the prime-base argument](RAT_CHANGES.md#6-a-lower-bound-on-the-squarefree-kernel-at-subexponential-heights). For \(y>1\) the third theorem bounds \(m\) by \((10q^2)^{40q}\exp(11q h)\).

### A quadratic with small coefficients

Let \(a=a_{i-1}\), \(g=g_{i-1}\), \(r=g a_i\). At \(x=d_{i-1}\) we have
\[
 f(X)=aX^2-rX+g r_i,\qquad f(x)=r d_i .                   \tag{P2}
\]
Indeed \(x(ax-r)=b_{i-1}d_{i-1}=g b_i\). Each coefficient and the multiplier \(r\) are at most \(4a\), since \(g r_i<2g a_i=2r\). The discriminant is nonzero by \(\gcd(a,r)=1\), \(a>1\). From the [established growth of the labels](repo-latest/docs/THEORY_REPORT_R2.md), \(\log\log x=i\log2+O(1)\).

In (P1) take \(B=r\prod_p p^{v_p(d_i)\bmod m}\). It follows, for every \(m\ge3\), that
\[
 i\log2-O(1)
 \le 112m^3\log12+64m^2\{\log(4a)+(m-1)W_m(d_i)\}.       \tag{P3}
\]
Thus \(W_m(d_i)\gg i/m^3\) uniformly when \(m^3+m^2\log(4a)=o(i)\). For \(m=2\), [the normalized quartic](SOURCE.md#normalized-quartics-and-an-unrestricted-deficit-bound) gives \(W_2(d_i)\ge ci-2\log a_{i-2}-O(1)\), \(c=\log 2/12800\).

**No perfect powers at small heights.** If \(d_i=y^m\) with \(m\ge3\), take \(B=r\). For late \(i\), \(y>1\). The bound on \(m\) gives \(m\ll a^{22}\), whence (P1) implies \(i\ll a^{66}\). In particular along indices where \(a_{i-1}=o(i^{1/66})\) and \(\log a_{i-2}=o(i)\), every sufficiently late \(d_i\) has exponent gcd one. These are local height conditions. No rise hypothesis is needed.

### Simultaneous consequences for a rise cap of three

Suppose the numerators are unbounded with all sufficiently late rises at most three. For **every** function \(M(i)=o((i/\log i)^{1/6})\), every late \(i\) and all integers \(2\le m\le M(i)\), there is a prime \(p\mid d_i\) absent from all earlier sources with
\[
 m\nmid v_p(d_i),\qquad \log p\gg \sqrt{i/m^3}.             \tag{P4}
\]
Indeed take \(Y=C(i+1)\) large enough to exceed the initial denominator, all past cancellations and the next numerator. The [refinement of (16)](SOURCE.md#prime-bases) gives \(\sum_{p\mid d_i,\,p\le Y}\log p=O(\sqrt{i\log i})\). This is \(o(i/m^3)\) throughout the range, so the primes above \(Y\) with the required exponents have total log \(\gg i/m^3\) by (P3) and the quartic bound. They are fresh and persist into \(b_{i+1}\). By [the two-prime estimate (G8)](repo-latest/docs/R2_GROWTH.md#4-an-unconditional-restriction-from-the-numerator-after-the-loss) their logs are separated by at least \(\log 2\). Thus their sum is \(O((\max\log p)^2)\). This proves (P4). Different \(m\)'s may require different primes.

For any fixed \(k\ge2\), all sufficiently late labels are therefore independent modulo rational \(k\)-th powers. To see this, suppose a finite product with signed exponents is a \(k\)-th power. Take the last label with exponent \(e\) not divisible by \(k\), and use (P4) at \(m=k/\gcd(k,e)\). The fresh prime at this label gives a nonzero valuation modulo \(k\), a contradiction. The same argument works with the same onset for every \(k\) up to a prescribed fixed bound.

### One selection works for all smooth exponents

The same method gives a different tradeoff when the numerators grow polynomially, with **no restriction on the rises**. Suppose \(a_i=O((i+1)^A)\) for fixed \(A\). For \(2\le M\le N^{1/3}\), delete at most
\[
 O\!\left(M^3(1+\log(N/M^3))\right)                         \tag{P5}
\]
labels among the first \(N\). The remaining labels are independent modulo rational \(k\)-th powers **simultaneously for every \(k\ge2\) whose prime factors are at most \(M\)**. Thus \(M=o(N^{1/3})\) is allowed with a vanishing fraction of deletions.

Indeed, for \(i\ge C M^3\) with a sufficiently large fixed \(C\), both (P3) and (S1) give
\[
 \min_{2\le m\le M} W_m(d_i)\ \ge c_0 i/M^3
\]
for some \(c_0>0\) independent of \(M,i\). To check uniformity, \(M^3/i\le1/C\) and \(M^2\log(i+1)/i\ll(1+\log C)/C\) in this range. In a dyadic block \(t\le i<2t\), \(t\ge CM^3\), the total over \(i\) of the sum of \(\log p\) for primes dividing \(d_i\) that divide \(b_0\) or a previous label is at most \(\log G_{2t}=O(t)\). Each use after the first costs at least one unit of that prime's cancellation valuation in aggregate, by the [source count](SOURCE.md). Truncate the block at \(N\) if necessary.

If even **one** prime \(\ell\le M\) lacks a fresh \(p\) with \(\ell\nmid v_p(d_i)\), the sum charged at this index is at least \(c_0t/M^3\). There are \(O(M^3)\) such indices per block, with no additional factor for counting the possible \(\ell\)'s. Discarding them and the initial segment gives (P5). At the last exponent \(e\) not divisible by \(k\) in a putative relation, choose \(\ell\mid k\) with \(v_\ell(e)<v_\ell(k)\). The fresh prime for this \(\ell\) contradicts the relation. The same argument strengthens (P4) to all exponents with prime factors up to the indicated bound. For any fixed \(M\), (P5) also holds when \(\log a_i=o(i)\), allowing a constant depending on \(M\) and the trajectory.

## 3. Gcd one even after erasing a moving set of primes

The next argument treats unbounded power exponents. It uses the classical linear forms estimate stated in [§1 of the prime-base argument](RAT_CHANGES.md#1-a-lower-bound-off-a-moving-set-of-primes), from [Baker–Wüstholz as presented by Beukers](https://webspace.science.uu.nl/~beuke106/diophantine/LinearForms.pdf#page=2). The important step is to reduce the exponents of **both** prime ideals and units modulo the proposed power. This makes the coefficient bound in the logarithm estimate depend on \(m\).

**Lemma.** Consider a sequence of positive integers \(D=D_i\) with \(\log D\asymp 2^i\), \(W_2(D)\gg i\), represented by
\[
 AX^2+BX+C=J D,\quad A,J,X>0,\quad\Delta=B^2-4AC\ne0 .
\]
The coefficients and \(J,X\) are integers. Let \(H\ge3\) bound the absolute coefficients and \(J\). Enlarge any set of primes to \(S\) by including every prime of \(2AJ\Delta\), set \(t=|S|\), \(P=\max(S\cup\{3\})\), and assume
\[
 (1+t)\log((2+t)H\log(2P))=o(\log i).                      \tag{P6}
\]
Then for all sufficiently large \(i\), the exponents \(v_p(D)>0\) at \(p\notin S\) have gcd one. This also holds outside the original set.

**Proof.** Write \(D_*=\log D\). Condition (P6) gives \(H=i^{o(1)}\) and \(t\log(2P)=i^{o(1)}\). Since \(W_2(D)\gg i\), the part outside \(S\) is greater than one and cannot be a square. Suppose it is an \(m\)-th power for some \(3\le m\le D_*/\log 2\). Put \(Z=2AX+B\), \(\alpha=Z+\sqrt\Delta\), \(\beta=Z-\sqrt\Delta\). Then \(\alpha\beta=4AJD\). The rational integer \(Z\) is positive for large \(i\) and \(\log Z=D_*/2+O(\log H)\).

Suppose first that \(\Delta\) is nonsquare. Work in the quadratic field \(K=\mathbb Q(\sqrt\Delta)\), and denote conjugation by a bar. For primes outside \(S\), \(\alpha\) and \(\beta\) share no prime ideals since their difference divides \(4\Delta\) in the ring of integers. Thus every valuation of \((\alpha)\) above those primes is a multiple of \(m\). At the remaining prime ideals reduce exponents modulo \(m\), obtaining
\[
 (\alpha)=\mathfrak a^m\prod_{\mathfrak p\mid S}\mathfrak p^{e_\mathfrak p},
 \qquad 0\le e_\mathfrak p<m
\]
with \(\mathfrak a\) integral.

Here are details for uniformity in the field. Its class number \(h\) is \(H^{O(1)}\). Indeed for any integral ideal \(I\) a symmetric square in the ordinary lattice embedding gives a nonzero \(u\in I\) of absolute norm \(\ll\sqrt{|\Delta|}N(I)\). The ideal \((u)I^{-1}\) represents the inverse class and has norm \(O(\sqrt{|\Delta|})\), so counting sublattices of bounded index proves the bound. In the real case the least positive logarithm of an absolute unit embedding is at most \(H^{O(1)}\), by the rectangular lattice argument in [§1](RAT_CHANGES.md#1-a-lower-bound-off-a-moving-set-of-primes). These logarithms form a discrete group since bounded logarithms bound both embeddings and hence give finitely many lattice points. Choose a generator \(\varepsilon\) up to sign. In the imaginary case all units are roots of unity and we omit \(\varepsilon\).

Take generators \(\pi_\mathfrak p\) of \(\mathfrak p^h\), balanced at the two embeddings by a unit in the real case. Each has absolute embedding logarithms bounded in magnitude by \(H^{O(1)}\log(2P)\), by its norm and the preceding unit bound. Taking a generator of \(\mathfrak a^h\) and absorbing \(m\)-th powers of units into it gives
\[
 \alpha^h=\xi\,\varepsilon^s\,\gamma^m\prod_{\mathfrak p\mid S}\pi_\mathfrak p^{e_\mathfrak p},
 \qquad 0\le s<m,
\]
where \(\xi\) is a root of unity and \(\gamma\) is an algebraic integer. The identity bounds the logs of both absolute embeddings of \(\gamma\) in magnitude by
\[
 H^{O(1)}(D_*/m+1+t\log(2P)).
\]
Divide by the conjugate identity. For each algebraic integer \(u\) in the product, the quotient \(u/\bar u\) satisfies \(N(u)T^2-(u^2+\bar u^2)T+N(u)=0\), so the same bounds, up to absolute constants and an additive one, bound the log coefficient heights used in the linear forms estimate.

The product \((\alpha/\beta)^h\) differs from one and has distance from one at most \(\exp(-D_*/3)\) for large \(i\). Indeed \(\alpha/\beta-1=2\sqrt{\Delta}/\beta\) and \(h\le H^{O(1)}\), so the first-order term in the binomial expansion dominates the rest. The product contains at most \(2t+3\) terms with exponents at most \(m\). The linear forms estimate now gives
\[
 D_* \ll
 \exp\!\left(O((t+1)\log((t+2)H\log(2P)))\right)
 \log(2m)\,(D_*/m+1+t\log(2P)).                              \tag{P7}
\]

If \(\Delta\) is a square, \(\alpha,\beta\) are positive integers. Write each as an \(m\)-th power times a product over \(S\) with exponents below \(m\). Their gcd has no prime outside \(S\). The ratio of their power bases has log height \(O((D_*+\log H)/m)\). Applying the same estimate to \(\alpha/\beta\) gives (P7) directly.

By (P6) the exponential factor in (P7) is \(i^{o(1)}\). Since \(\log(2m)=O(i)\), the last two terms inside the parentheses contribute \(o(D_*)\). Thus \(m/\log(2m)\le i^{o(1)}\), implying \(m=i^{o(1)}\). Finally the original quadratic equals \(J\prod_{p\in S}p^{v_p(D)\bmod m}\) times an \(m\)-th power. The log of this multiplier is at most \(\log H+m t\log(2P)=i^{o(1)}\). By (P1), \(\log\log X\le i^{o(1)}\), contradicting \(\log\log X=i\log2+O(1)\). This proves the lemma. \(\square\)

### Applications

1. **A single onset for every power modulus.** Suppose \(a_i=o(\log(i+2))\). The maximum of \(a_j\) through \(i\) is then \(o(\log i)\). Choose \(Y_i\) to exceed this maximum and \(b_0\) while still \(o(\log i)\). Apply the lemma to (P2) and all primes up to \(Y_i\). The condition \(W_2(d_i)\gg i\) follows from (S1). In (P6) one has \(H=O(Y_i)\), \(P=O(Y_i^2)\) after enlargement, and \(t=O(Y_i/\log Y_i+\log Y_i)\) by Chebyshev and the size of \(2AJ\Delta\). Thus the left hand side is \(O(Y_i)=o(\log i)\). Since \(g_j<a_j\), every prime above \(Y_i\) in \(d_i\) is fresh. These fresh exponents have gcd one at every sufficiently late \(i\). By the last-index argument in §2, the entire sequence of labels after a **single** finite cutoff is independent modulo rational \(k\)-th powers for **all** \(k\ge2\). This includes all bounded trajectories with arbitrary cancellations. The assertion is stronger than independence modulo any one fixed \(k\).

2. **A bounded trajectory allows erasures.** At bounded height, besides all the fixed primes of the numerators and cancellations, one can erase any \(o(\log i/\log\log i)\) primes of size \(i^{O(1)}\) at each label and retain exponent gcd one. These sets can depend on the factorization. For this conclusion all surviving primes on late labels are unique among all labels if the erased set includes all cancellation primes.

3. **The eight-cycle.** The last conclusion applies to the two factors \(u,v\) separately. They have fixed quadratic representations \(M(z)=J u,\ L(z)=J'v\) from §1, with \(\log u,\log v\asymp 2^i\) at step \(i\) of the split label. To verify the quantitative \(W_2\) hypothesis, write \(z=R(t)=t(t+13)/8\) at the preceding phase 6. Both \(64M(R(t))\) and \(64L(R(t))\) are integral squarefree quartics. Indeed \(M,L\) have distinct non-real roots and \(R\) has a real critical value. Each quartic equals a bounded positive multiplier times the relevant factor. Formula (15) of [the prime-base argument](RAT_CHANGES.md#6-a-lower-bound-on-the-squarefree-kernel-at-subexponential-heights) gives \(W_2(u),W_2(v)\ge ci-O(1)\). For instance, take the multiplier in that estimate to be the squarefree kernel of the quartic value, whose log is at most \(W_2(u)+O(1)\) for the first quartic.

Consequently the **nine factors per period**, collected over every sufficiently late period, are independent modulo every rational \(k\)-th power simultaneously, even after the indicated erasures. Their supports are disjoint. This conclusion neither asserts that the exponents are all one nor forces many primes in each factor. In particular, a prime label is entirely compatible with exponent gcd one. These tests alone do not decide whether a diagonal integer can stay legal.
