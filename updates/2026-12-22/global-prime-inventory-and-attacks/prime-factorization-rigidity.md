# Prime-factorization rigidity at the critical cancellation exponent

**Status: OPEN_PARTIAL.** Paper-level result; no Lean verification claimed; does not solve Erdős #282.

**I did not obtain a complete proof or disproof of Erdős #282.** In particular, I found neither an integer realization of an infinite surviving word nor an argument excluding all such realizations.

The strongest obstruction I obtained is a rigidity phenomenon for the *prime factorizations of the greedy choices*. It comes from rescaling the entire prime-power inventory of a hypothetical infinite trajectory, rather than counting prime powers in a single finite height window.

It strengthens the supplied prime-band obstruction: the argument gives a bounded number of composite choices on a macroscopic climb at **every sufficiently large height**, and survives a positive relaxation of the critical cancellation exponent.

## Prime-factorization rigidity at the critical exponent

Write \(a_i/b_i\) for the reduced positive remainders, \(n_i\) for the odd choices, and \(g_i\) for the cancellation factors, after discarding the initial prefix where deletion matters.

Suppose a hypothetical counterexample has unbounded \(a_i\) and, for some fixed odd integer \(d\ge3\), eventually satisfies
\[
a_{i+1}\le a_i+d.
\]
Put
\[
k=d-1,\qquad B=2^k-1,\qquad
\eta=\lim_{R\to\infty}\sup_{a_i\ge R}\frac{\log g_i}{\log a_i}.
\]

I obtain the following necessary conditions:
\[
\boxed{\eta\ge \frac{2}{2^{d-1}-1}.}
\]

Moreover, there exist constants \(\epsilon_d>0\) and \(C_d<\infty\) such that if
\[
\eta\le \frac2B+\epsilon_d,
\]
then the following holds for **every sufficiently large \(H\)**.

Let \(t\) be the first index reaching \(4H/3\), let \(\ell\) be the index immediately after the last visit below \(H\) before \(t\), and let \(v\) be the first index between \(\ell\) and \(t\) reaching \(5H/4\). Then
\[
\boxed{\#\{i\in[\ell,v):n_i\text{ is composite}\}\le C_d.}
\]

In particular, there must be a consecutive stretch of prime choices with both length and net numerator gain \(\gg_d H\).

For \(d=3\), the critical exponent is \(2/3\). The positive slack is important: this conclusion does not require an eventual inequality \(a_i\le C a_{i+1}^3\).

Here is my argument.

### 1. A prime-power packing inequality

The reduced equations are
\[
a_i n_i-b_i=g_i a_{i+1},\qquad
b_i n_i=g_i b_{i+1}.
\]
Discard a further prefix so the rise bound holds throughout.

Suppose \(k=d-1\) distinct odd primes \(p_1,\ldots,p_k\), none dividing \(d\), occur in \(b_s\) with valuations at least \(e_1,\ldots,e_k\), respectively.

Choose, by CRT, an even multiple \(c\) of \(d\) satisfying
\[
p_j\mid c-d+2j\qquad(1\le j\le d-1),
\]
with
\[
a_s+2d<c\le a_s+2d+2d\prod_jp_j.
\]

As long as those primes remain in the denominator, all the odd heights
\[
c-d+2,\ c-d+4,\ldots,c+d-2
\]
are forbidden.

The odd numerators in the trajectory are separated by two steps, hence their upward increments are at most \(2d\). Crossing this forbidden interval would require the exact three-term pattern
\[
c-d,\quad c,\quad c+d.
\]
But consecutive reduced numerators are coprime, whereas \(d\mid c\). This is impossible.

Consequently, unboundedness forces a valuation loss at one of the specified primes before the numerator exceeds
\[
a_s+O_d\left(\prod_jp_j\right).
\]

A decrease of a denominator valuation initially at least \(e\) requires cancellation divisible by \(p^{e+1}\). Indeed, if the valuations of \(b_i\) and \(n_i\) differ, the new denominator valuation is their maximum; a decrease requires equal valuations and cancellation exceeding that common valuation.

Thus, whenever \(g_i\le C a_i^\gamma\), we have
\[
2\min_j w_j
\le
\log C+\gamma\log\left(a_s+O_d\left(\prod_jp_j\right)\right),
\tag{1}
\]
where
\[
u_j=\log p_j,\qquad w_j=\frac{e_j+1}{2}\log p_j.
\]

The distinction between \(u_j\) and \(w_j\) is essential here.

### 2. The limiting packing problem has a unique solution

The following purely combinatorial observation is the central point.

Consider a collection of objects with three quantities
\[
m>0,\qquad 0\le u\le m,\qquad w=\frac{m+u}{2},
\]
where either \(u=m\) or \(u\le m/2\).

Suppose every selection of \(k\) distinct objects satisfies
\[
B\min w\le \sum u,\qquad B=2^k-1.
\tag{2}
\]

Suppose also that there are disjoint groups indexed by \(r\in\mathbb Z\), the objects in group \(r\) having total mass exactly \(2^r\). Allow additional objects outside these groups.

**Then every group consists of exactly one object with \(m=u=w=2^r\), and there are no additional objects.**

To prove this, first observe that the number of objects with weights in \([x,y]\) is at most
\[
k-1+\log_2(y/x).
\tag{3}
\]

Indeed, order their weights as \(w_1\le\cdots\le w_N\). Applying (2) to \(k\) consecutive objects shows that for some \(1\le j\le k-1\),
\[
w_{i+j}\ge 2^j w_i.
\]
Otherwise their sum would be strictly less than
\[
(1+2+\cdots+2^{k-1})w_i=Bw_i.
\]
Iterating proves (3).

In particular, the total mass of all objects with \(w\le x\) is at most \(4kx\), by summing over dyadic intervals.

Every group \(r\) therefore contains an object with weight between \(2^r/(8k)\) and \(2^r\). Mark one such object per group.

Applying (3) to
\[
[2^{-N}/(8k),\,2^N]
\]
shows that there are only boundedly many unmarked objects in that interval, independently of \(N\). Thus there are only finitely many unmarked objects in the whole collection.

It follows that all sufficiently negative groups are singletons.

Among any \(k\) consecutive singleton groups, at least one has \(u=m\). Otherwise the right side of (2) is at most \(B2^r/2\), where \(r\) is the first group. Equality would require every \(u=m/2\), in which case the smallest weight is \(3\cdot 2^r/4\), again impossible.

Once a singleton group has \(u=m\), condition (2) forces the next \(k-1\) singleton groups to have \(u=m\) as well. Hence an entire negative tail consists of perfect singletons.

Now suppose all groups strictly below \(r\) are perfect singletons. Any other object must satisfy
\[
u\ge 2^r.
\tag{4}
\]

For if \(w\ge2^{r-k+1}\), apply (2) to that object and the preceding \(k-1\) perfect singletons, obtaining
\[
u\ge B2^{r-k+1}-\sum_{j=r-k+1}^{r-1}2^j=2^r.
\]
If instead \(2^h\le w<2^{h+1}\) for \(h<r-k+1\), the same argument starting at group \(h\) gives
\[
u\ge2^{h+k-1}\ge2^{h+1}>w,
\]
which is impossible.

Since group \(r\) has total mass \(2^r\), (4) forces it to be a perfect singleton too. Induction proves the assertion, including the exclusion of any additional object.

This also shows that replacing \(B\) in (2) by any strictly larger coefficient makes such a collection impossible.

### 3. Why these limiting groups arise from greedy choices

Write \(y_i=b_i/a_i\) and \(s_i=g_i a_{i+1}/a_i\). We have
\[
y_{i+1}=y_i+y_i^2/s_i,\qquad 1/a_i\le s_i<2.
\]
Since \(a_i\le a_0+di\), there is a constant \(\kappa>0\) such that
\[
\log n_i=\kappa 2^i+O(\log(i+2)).
\tag{5}
\]
This follows by summing the bounded-by-\(O(\log i)\) errors in
\(\log y_{i+1}-2\log y_i\), with the usual dyadic weights.

A prime power \(p^e\Vert n_i\) naturally contributes the quantities
\[
m=e\log p,\qquad u=\log p,\qquad w=\frac{e+1}{2}\log p.
\]
These obey exactly the relations in Section 2.

An important persistence fact is that if
\[
p^e>\max_{i\le j<t}g_j,
\]
then \(p^e\mid b_t\). Also, two prime powers exceeding the maximum cancellation cannot come from the same prime at two different choices before that cut. Both assertions follow from the valuation calculation in Section 1.

Consider cuts at which all the preceding numerator heights are at most \(2H\). Select indices \(j\) and normalizing scales
\[
L=\kappa2^j
\]
such that
\[
j\longrightarrow\infty,\qquad t-j\longrightarrow\infty,\qquad
\frac{L}{\log H}\longrightarrow\infty.
\tag{6}
\]

There are at most \(\omega(d)\) indices before the cut where a prime dividing \(d\) occurs in a choice to a power exceeding \(4H\), by persistence. Choose \(j\) at distances tending to infinity from these exceptional indices.

For each fixed integer \(r\), factor \(n_{j+r}\) and divide all its prime-power quantities \(m,u,w\) by \(L\). By (5), its total normalized mass tends to \(2^r\).

Here one must check that mass cannot disappear into infinitely many individually negligible factors.

At the local cut immediately after \(n_{j+r}\), the numerator is \(O(j)\). Prime powers below \(\exp(\sqrt j)\) contribute at most
\[
\exp(\sqrt j)\sqrt j=o(L)
\]
in total logarithmic mass. The larger powers persist at that local cut. Applying (1) there gives, when \(\gamma\to2/B\),
\[
(B-o(1))\min w\le\sum u.
\tag{7}
\]
The same argument as (3), using any fixed ratio strictly between \(1\) and \(2\) instead of \(2\), bounds the number of these factors in each dyadic weight interval by a constant depending only on \(d\).

Consequently, factors of normalized weight below \(\delta\) have total normalized mass \(O_d(\delta)+o(1)\). The primes dividing \(d\) contribute \(o(1)\) by the choice of \(j\) and (6).

We can therefore sort each group's weights and take a diagonal subsequence, retaining the full limiting mass \(2^r\) in every group.

Every positive limiting object corresponds to a prime power eventually exceeding \(4H\), by (6). All such objects persist simultaneously to the common cut \(t\), with distinct primes. Applying (1) at that cut and passing to the limit gives exactly (2).

The rigidity result in Section 2 now applies.

In particular, if \(\eta<2/B\), choose \(\eta<\gamma<2/B\). Take cuts at first crossings of arbitrarily large heights and choose \(j\) in the middle third of the index interval, avoiding the bounded number of exceptional indices. Conditions (6) hold. The limiting packing coefficient is then \(2/\gamma>B\), which is impossible.

This proves the cancellation-exponent lower bound.

### 4. Excluding arbitrarily many composite choices on the terminal climb

On the interval \([\ell,t)\) defined above,
\[
H\le a_i<4H/3,\qquad a_{i+1}\ge H.
\]
Hence
\[
g_i<\frac{2a_i}{a_{i+1}}<\frac83.
\]
Since \(g_i\) is odd, it equals \(1\).

In particular, the prime factors of different choices in this interval are disjoint, and they persist to \(b_t\).

Fix a number
\[
\frac1B<\alpha<\frac1k.
\]
For each composite choice in \([\ell,v)\), select its smallest prime divisor \(p\).

At most \(\omega(d)\) selected primes divide \(d\). Moreover, at most \(k-1\) of the other selected primes can be at most \(H^\alpha\). Otherwise the barrier of Section 1, applied just after the last of those \(k\) choices, would prevent a further gain exceeding
\[
O_d(H^{k\alpha})=o(H)
\]
without losing a prime. But the trajectory still has to move from at most \(5H/4+d\) to \(4H/3\), without cancellation.

Suppose now that the asserted uniform bound and positive slack were false. For each \(N\), take a trajectory with
\[
\eta\le2/B+1/N
\]
having arbitrarily large such climbs with more than \(N\) composite choices. Use
\[
g_i\le C_Na_i^{2/B+2/N}.
\]
Choose the height \(H\) sufficiently large in each trajectory to absorb its fixed constants in the limiting estimates above.

There are then unboundedly many distinct selected primes \(p>H^\alpha\). By (1) at the common cut \(t\), these primes satisfy (7), since \(\alpha>1/B\). In particular, only boundedly many lie in each dyadic interval of **logarithmic** size.

For each such prime put
\[
j=\left\lfloor\log_2\left(\frac{\log p}{\kappa}\right)\right\rfloor.
\]
Because the number per logarithmic interval is bounded, we may choose the primes so that (6) holds and \(j\) stays arbitrarily far from the exceptional indices associated with primes dividing \(d\). This selection also allows all the fixed trajectory-dependent constants to be negligible in the local estimates, by taking \(H\) sufficiently large before selecting \(j\).

Let \(i\) be the choice index from which the selected prime came. By construction,
\[
1\le\frac{\log p}{L}<2,\qquad
\log p\le\frac12\log n_i.
\tag{8}
\]

There are two possibilities after taking a subsequence.

* If \(i-j\) is bounded, the selected prime contributes an object in one of the limiting groups whose \(u\) is at most half the total mass of that group, by (8). This contradicts perfect-singleton rigidity.
* If \(i-j\to\infty\), the selected prime gives an additional positive-weight object outside every fixed limiting group. It persists to the common cut and satisfies the same packing inequalities. This contradicts the exclusion of additional objects.

Both possibilities are impossible, which proves the asserted uniform composite bound with some positive slack \(\epsilon_d\).

## Where the full problem remains open

The packing argument is powerful because the dyadic growth of the choices leaves exactly enough asymptotic capacity for one prime per choice at the critical exponent. Even an additional prime at an intermediate logarithmic scale breaks that limiting configuration.

But **a long sequence of prime choices is not itself a contradiction**. I cannot exclude the resulting macroscopic prime corridors. The argument also requires a finite rise cap and does not eliminate bounded surviving words.

In particular, it does not settle the integer-point obstruction on the first eight-letter cycle. I therefore cannot conclude that the original odd greedy algorithm always terminates.
