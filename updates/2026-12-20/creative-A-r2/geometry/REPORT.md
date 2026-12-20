# A sharp Lyapunov function and two obstructions to well-founded descent

**Scope.** [Geometry.lean](../proofs/Geometry.lean) proves the one-step height contraction in §2. The sharpness, weight classification and subsequent obstructions are paper arguments with separate Python tests. This work leaves both the solution and the disproof open. I use only fresh steps on reduced states \(x=a/b\) with \(b\) odd and \(0<2a<b\). This is a subset of the initial states in the target. On this subset the next reciprocal exceeds the selected denominator, since \(d-2<b/a\), \(b/a>2\), and
\[
 d=\min\{m\text{ odd}:m\ge b/a\},\quad r=ad-b,\quad
 g=\gcd(r,bd),\quad (a',b')=(r/g,bd/g).
\]
For \(r>0\) we have \(b'/a'=bd/r>d\), and \(r<2a\). In particular every positive step remains fresh. The [exact reduction in the previous notes](../odd-repo/docs/OPEN_EXPLORATION_DISCOVERY.md) explains how to strip an initial prefix for larger inputs.

## 1. What the two geometries actually see

On \(x\) a branch acts by the rational unipotent
\[
 U_d=\begin{pmatrix}1&-1/d\\0&1\end{pmatrix}.
\]
The integral representative \(\left(\begin{smallmatrix}d&-1\\0&d\end{smallmatrix}\right)\) is primitive with determinant \(d^2\), excluding membership in \(\mathrm{PGL}_2(\mathbb Z)\) for \(d>1\). A common real projective conjugation cannot put all branches into a discrete modular subgroup. They are distinct and tend to the identity. Every product is a translation, of trace 2 in this normalization, with the same fixed cusp. On the hyperbolic half-plane,
\[
 \cosh \operatorname{dist}(z,U_d z)=1+\frac{1}{2d^2(\Im z)^2}.
\]
In the 2-adic tree each \(U_d\in\mathrm{SL}_2(\mathbb Z_2)\) fixes the root. Products preserve depth from the root. At an odd prime \(p\), the distance from the root to its image by \(U_d\) is \(2v_p(d)\), since the primitive integral representative has elementary divisors \(1,d^2\). For a product of branches the same distance formula uses the denominator of the **reduced sum**. The movement at many different odd primes suggested the following test.

## 2. The least multiplicative denominator weight at the best contraction rate

For positive multiplicative weights \(W\) on odd integers with \(W(1)=1\), put \(\Phi_W(a,b)=a/W(b)\) and set the value at zero to zero. Write \(\omega(b)\) for the number of distinct prime divisors. Then
\[
 \boxed{\displaystyle W_*(b)=5^{\omega(b)}\,2^{-\mathbf{1}_{v_3(b)=1}},
 \qquad \Phi_{W_*}(a',b')<\tfrac25\Phi_{W_*}(a,b).}
\]
The step ratio has supremum \(2/5\). No positive weight depending just on \(b\), even without multiplicativity, can lower that supremum. Among multiplicative weights with this bound, \(W_*\) is pointwise least.

**Derivation via a rational height.** Let \(J(t)=\max(1,t/5)\) for positive integers except \(J(3)=6/5\). Define
\[
 Q(n)=\prod_{p^e\parallel n}J(p^e),\qquad H(x)=xQ(\operatorname{den}(x)).
\]
For odd \(n\), \(Q(n)=n/W_*(n)\), so this gives the boxed score. The following proof also handles even denominators. The function \(J\) is nondecreasing under divisibility, is at least 1 and satisfies \(J(u)J(v)\le J(uv)\). For the last inequality, if one argument is 1 or both are 2, use the definition. Otherwise one argument is at least 2, the other at least 3, giving factors bounded by \(u/2,2v/5\) after reordering. Thus \(Q(n)\le J(n)\). The reduced denominator \(b'\) divides \(\operatorname{lcm}(b,d)\), so comparison of prime powers gives \(Q(b')\le Q(b)Q(d)\). Finally
\[
 (x-1/d)J(d)<(2/5)x
\]
by \(x<1/2\) for \(d=3\), and by \((d-2)x<1\) otherwise. Multiplication by \(Q(b)\) gives the contraction. This derivation is the statement [OddHeight.contract](../proofs/Geometry.lean) with \(H\) defined directly by \(J,Q\). The translation to the \(\omega\)-formula for odd \(b\) is on paper. The [Lean transcript](lean.log) reports only propext, Classical.choice and Quot.sound.

**Local calculation.** For \(p\mid d\), write \(D=v_p(d)\), \(B=v_p(b)\), \(G=v_p(g)\) and \(E=B+D-G\). The possible exponents are
\[
 G=\min(B,D)\ \ (B\ne D),\qquad D\le G\le 2D\ \ (B=D).
\]
This follows from \(\gcd(a,b)=1\). No primes outside \(d\) divide \(g\). Define
\[
 L_{p,B,D,G}=\frac{W(p^B)}{p^G W(p^E)}.
\]
The exact ratio on a positive step is \((r/a)\prod_{p\mid d}L_{p,B,D,G}\), where \(r/a<1\) for \(d=3\), and \(r/a<2\) otherwise.

For \(W_*\) and \(p\ge5\), the cases \(B=0\), \(B>0,E>0\), \(B>0,E=0\) give respectively \(1/5,\ \le 1/p,\ 5/p^{2D}\). For \(p=3,D=1\) the largest value is \(2/5\). For \(p=3,D\ge2\), the cases \(B=0,1\) give \(1/5,1/6\). If \(B\ge2\), the cases \(E\ge2,E=1,E=0\) give at most \(1/9,2/27,5/81\). Thus \(d=3\) has the required bound. Every larger \(d\) supplies a factor \(\le1/5\) and the rest are \(\le1\).

**Optimality.** Let \(a=250t+8,\ b=750t+25=3a+1\), \(t\ge0\). Here \(d=g=5,\ b'=b,\ a'=(2a-1)/5\). The ratio tends to \(2/5\) independently of \(W\). To see minimality, take \(d=p^D\) and let \(\lambda=1\) if \(d=3\), \(\lambda=2\) otherwise. Let \(a\) range over positive even multiples of \(p\), and \(b=(d-\lambda)a+1\). Here \(b\) is odd, \(\gcd(a,b)=\gcd(d,b)=1\), and the ratio approaches \(\lambda/W(p^D)\). Hence \(W(3)\ge5/2\) and \(W(p^D)\ge5\) for every other prime power.

**Full classification.** For any \(0<C\le1\), the multiplicative weights attaining a strict step bound \(<C\) are exactly those satisfying
\[
 \lambda L_{p,B,D,G}\le C
\]
for all the local triples above, with \(\lambda\) defined for the single prime power \(p^D\). Sufficiency follows by taking the product, since a composite \(d>3\) contains at least one prime power other than 3. For necessity use the same \(b=(p^D-\lambda)a+1\). If \(B\ne D\), prescribe \(b\equiv p^B\bmod p^{B+1}\), possible as the coefficient of \(a\) is a unit modulo \(p\). If \(B=D\) and \(G=D+s\), prescribe
\(\lambda a-1\equiv p^{D+s}u\bmod p^{D+s+1}\), with \(u\) a unit and, when \(s=0\), \(u\not\equiv\lambda^{-1}\bmod p\). Then \(v_p(b)=D\) and the specified \(G\) occurs. In all cases take \(a\) arbitrarily large and even by CRT. The ratio tends to \(\lambda L_{p,B,D,G}\).

**Other weights.** The least multiplicative weight for strict decrease alone is \(W(3)=1\) and \(W(p^D)=2\) on all other prime powers. This follows from \(B=0\) and the same local inequalities. The simpler \(2^{\omega(b)}\) also works. For \(W=2^{\Omega(b)}\), where \(\Omega\) counts with multiplicity, a positive limiting value on an infinite orbit occurs exactly when, eventually, \(g_i=1\), every \(d_i\) is prime, and
\[
 \sum_i (2a_i-r_i)/a_i<\infty.
\]
Indeed \(g>1\) gives ratio at most \((2/3)^{\Omega(g)}\) because \(\Omega(d)\ge1\). An uncancelled composite digit gives ratio \(<1/2\). The remaining steps have ratio \(1-(2a-r)/(2a)\), so the ordinary positive-product criterion applies.

**Why rounding cannot finish the proof.** For any such strictly decreasing multiplicative score \(C\le1\), every monotone map of its positive values into a well-order has a least attained value. Fix any finite horizon. Section 3 gives arbitrarily long positive paths with \(a_0=8\) and \(b_0\) in an arithmetic progression whose modulus has prime support \(\{2,11,13\}\). Impose divisibility of \(b_0\) by arbitrarily many additional primes by CRT. Each such prime contributes a factor of at least 2 to the weight, so \(\Phi_W\) can start below any prescribed positive level. The rounded score can then start at its least positive-state value and stay there throughout the horizon. The geometric contraction itself permits convergence to zero without termination. For example, the same height theorem applies to the even-denominator input \(1/4\), whose odd greedy orbit is infinite. Every finite sum of odd unit fractions has odd reduced denominator, so it cannot equal \(1/4\). This example is outside the target domain.

## 3. A simultaneous-place obstruction with a logarithmic horizon

Fix finitely many primes. For each of the four numerators \(a=8,11,13,16\), allow finitely many nonzero polynomials \(P_a\in\mathbb Q[T]\) at those primes. Observe \(a\), the exact valuations \(v_p(P_a(b))\), and the units \(p^{-v_p(P_a(b))}P_a(b)\) modulo any fixed powers of \(p\). Treat zeros separately. Ordinary residues may be included by observing \(P_a(T)=T\).

Consider any totally ordered score which, on each fixed observation value, is eventually nondecreasing with \(b\). The threshold may depend on the observation. For every
\[
 c<8/\log(2^{10}11^2 13^2)
\]
with \(c>0\), there are arbitrarily large positive inputs on which **no** drop from the starting score occurs during the next \(\lfloor c\log b\rfloor\) steps. Logs are natural. This includes momentary increases followed by a proposed adaptive drop anywhere in the window. Ordinary continued-fraction tails after removing the integer part of \(b/a\) depend on \(a,b\bmod a\). The nearest-even version uses \(b\bmod 2a\). Polynomial or rational matrix entries give the stated observations at finite primes. The hypothesis on the real cost still matters.

Here is the re-used ingredient from [the prior inverse-branch calculation, §6](../odd-repo/docs/THEORY_REPORT.md). The periodic numerators
\[
 A=(8,11,16,13,16,11,8,13)
\]
admit no-cancellation paths of arbitrary finite length, via \(f_j(T)=T(T+A_{j+1})/A_j\) with cyclic subscripts. For completeness the necessary full branches are listed here. Indices start at zero.

| Prime | Start phases | Block length | Regular input residues | Target |
|---|---|---|---|---|
| 2 | 1, 3 | 2 | \(7,9\bmod16\) | odd |
| 2 | 5, 7 | 2 | \(1,7\bmod8\) | odd |
| 11 | 2 | 4 | \(4,5\bmod11\) | \(\mathbb Z_{11}\) |
| 11 | 6 | 4 | \(1,3,6,8\bmod11\) | \(\mathbb Z_{11}\) |
| 13 | 0 | 4 | \(4,11\bmod13\) | \(\mathbb Z_{13}\) |
| 13 | 4 | 4 | \(6,9\bmod13\) | \(\mathbb Z_{13}\) |

[local.py](local.py) verifies these finite rows directly. On one residue class the secant quotient of \(f_j\) is \((x+y+A_{j+1})/A_j\). At odd primes all four numerator secants are units and the last division consumes one digit. At 2 the first secant numerator has valuation 1 and the second has valuation 0, and the second denominator is \(16\) or \(8\). The exact expansion on a listed ball is consequently \(11,13\), or \(2^3,2^2\) respectively. This proves surjectivity onto the target, since after rescaling it gives an isometry of \(\mathbb Z_p\) into itself, bijective at each finite precision. The tests ensure \(A_j\mid b_j+A_{j+1}\), oddness of the quotient and coprimality of \(b_j,A_j\) when combined across the three primes. With \(b_j>2A_j\), these are exact greedy steps, because \(0<A_{j+1}<2A_j\).

**Avoiding exceptional valuation loci.** At each of the three primes independently choose a word of \(m\) full periods of inverse branches starting in its natural block phase. The composition contracts the complete target and has a unique fixed point. There are \(16^m,8^m,4^m\) distinct periodic starting points respectively, by disjointness of the branch domains. We can avoid every prescribed polynomial zero at every phase. At a fixed offset within one period each such zero has boundedly many preimages under the nonconstant phase polynomial. Rotating a branch word by whole periods permutes the list of starting points, so at most \(O(m)\) words are excluded. Use the same sufficiently large \(m\) at all three primes and align the resulting periodic trajectories by phase.

For any additional observed prime \(p\), choose the coordinate at phase zero equal to \(p^M\) for sufficiently large fixed \(M\). The eight-step return \(F\) has \(p\)-integral coefficients, \(F(0)=0,\ F'(0)=1\) by telescoping. Hence all period starts are congruent to \(p^M\bmod p^{2M}\). Every observed polynomial composed with a fixed phase map is nonzero. At these starts its lowest nonzero Taylor term at zero fixes its valuation and the requested unit digits for large \(M\), uniformly over all periods. Thus the **observations** have common period \(8m\), including at any extra primes.

**Back to integers.** For any start phase in this \(8m\)-cycle, prescribing the next \(8N\) steps and all the chosen observations costs an arithmetic progression of modulus at most
\[
 C_0(2^{10}11^2 13^2)^N .
\]
Indeed the listed contractions consume exactly \(10,2,2\) digits per whole period on their regular branches. A fixed precision buffer handles incomplete blocks, all domain tests, and the finite observations at nonzero values. At the extra primes the phase maps are nonexpanding and the observations need only fixed precision. CRT now applies. For each phase, choose one representative in \([X,2X]\) with \(N=\lceil c\log(2X)/8\rceil\), possible since the modulus is \(o(X)\). Select the representative with smallest score among these \(8m\) candidates. Its next denominator exceeds \(2X\) for large \(X\), by quadratic growth, and so do all later ones in the window. Each later observation matches one of the candidates. Eventual monotonicity within that observation gives a score at least as large as that candidate's, hence at least the starting score. This proves the obstruction. The construction chooses a new starting integer for each horizon.

## 4. A different obstruction covering digit energies and arbitrary finite colorings

Fix any finite collection of bases \(q\ge2\) and digit words in them. Count overlapping occurrences in the standard expansion of \(b\). Allow any finite coloring of the states, even one depending on all digits. Suppose that within each color a score cannot decrease when \(b\) and every listed word count increase. One may also require the numerator to remain equal, denominator divisibility \(b\mid\tilde b\), and equality of the finite-prime observations of §3 before applying this monotonicity. Then the score cannot force a drop on **any fixed bounded adaptive horizon**. A strict average drop over any distribution on the next \(K\) scores would also imply an individual drop and is excluded under the same hypotheses.

To prove this, fix \(K\), and choose a path of length exceeding \(K\) times the number of colors refined by observation phases and numerator. Section 3 supplies an entire progression \(b_0=u+Mt\) of legal starts, with all observations periodic over that prescribed path. Its denominators are polynomial values
\[
 b_j=P_j(t),\qquad \deg P_j=2^j,
\]
with rational coefficients, positive leading coefficients and integer values. They form a divisibility chain. For typical sufficiently large \(t\), every word \(w\) of length \(h\) in each selected base occurs in \(P_j(t)\)
\[
 (q^{-h}2^j+o(1))\log_q t
\]
times simultaneously over this **fixed finite** list. Thus the counts increase at every step. A sequence of adaptive drops of step lengths at most \(K\) would repeat a refined color before the path ends. The later state in that color dominates the earlier one, a contradiction.

**Digit lemma proof.** Let \(P\) have degree \(d\ge1\) as above and sample \(t\) uniformly in \([X,2X]\cap\mathbb Z\). Write \(L=\log_q X\). For fixed small \(\epsilon>0\), keep the positions \(\epsilon L\le j\le(d-\epsilon)L\). A word ending at the corresponding boundary is determined by \(\{P(t)/q^j\}\) lying in a half-open interval of length \(q^{-h}\). These fractions are asymptotically uniform, and pairs at separation \(\ge\epsilon L\) are jointly asymptotically uniform, uniformly in the permitted positions. It suffices to test each fixed nonzero Fourier mode, by approximating interval indicators above and below with trigonometric polynomials. For clarity, use continuous piecewise-linear envelopes and convolve with the normalized kernels \(m^{-1}|\sum_{r=0}^{m-1}e^{2\pi irx}|^2\), whose masses outside any fixed neighborhood of zero tend to zero. A vanishing constant adjustment makes the approximations one-sided.

For either a single mode or two separated positions, the phase is a polynomial \(Q(t)\) with leading coefficient \(\alpha\). The reduced denominator \(R\) of \(d!\alpha\) lies between \(X^\delta\) and \(X^{d-\delta}\) for some fixed \(\delta>0\). Indeed for distinct \(j<k\), the numerator of \(m/q^j+n/q^k\) over \(q^k\) is \(m q^{k-j}+n\), whose valuations at every prime dividing \(q\) equal those of the fixed \(n\ne0\) for large separation. Fixed rational factors change \(R\) by bounded factors. Zero components reduce to single modes.

For \(d=1\) the normalized geometric sum is \(O(R/X)\). For \(d\ge2\), expand the squared exponential sum by differences, use Cauchy–Schwarz on the shift variables, and repeat to order \(d-1\). More explicitly, at order \(s\) the \(2^s\)-th power of the normalized sum is bounded by \(O_d(1/X)\) plus a constant times \(X^{-s}\) times the sum over the \(s\) nonzero shifts of the absolute normalized inner sum on the intersection interval. Squaring and applying Cauchy–Schwarz to this average gives the next order by the same difference expansion. The final phase is linear with slope \(d!\alpha h_1\cdots h_{d-1}\). After the geometric-sum estimate the bound is
\[
 O_d(X^{-1})+
 O_d\!\left(X^{-d}\sum_{1\le h_i\le X}
 \min(X,\|d!\alpha h_1\cdots h_{d-1}\|^{-1})\right)
\]
for integral \(X\), interpreting zero distance as the first argument of the minimum. Grouping by the product costs at most \(O_{d,\eta}(X^\eta)\) in multiplicity for every \(\eta>0\). For a prime exponent \(e\) there are \(\binom{e+d-2}{d-2}\) distributions among the factors. This is bounded by \(p^{e\eta/(d-1)}\) for all sufficiently large primes, and by a fixed multiple for each smaller prime. Each block of \(R\) products contributes \(O(X+R\log(2R))\), so the sum term is
\[
 O_{d,\eta}\!\left(
 X^\eta\left[R^{-1}+X^{-1}\log(2R)+X^{1-d}+R X^{-d}\log(2R)\right]\right)=o(1)
\]
for small enough \(\eta\). This proves the uniformity assertions. The omitted boundary positions are \(O(\epsilon L+1)\) and the close pairs are \(O(\epsilon L^2+L)\). Consequently the mean square error of the count divided by \(L\), relative to \(d q^{-h}\), is \(O(\epsilon)+o(1)\). Let \(\epsilon\) tend to zero and take the finite union of exceptional sets. No estimate uniform in growing path length is used.

## 5. Exact search and interpretation

Run from the workspace root.

~~~sh
python3 geometry/local.py
python3 geometry/sweep.py
f="$PWD/proofs/Geometry.lean"
(cd $FORMAL_CONJECTURES_DIR && flock /tmp/math-sprint-lean-build.lock lake env lean "$f")
~~~

The [search](sweep.py) uses 4,455 origins, including all reduced \(2\le a<b/2\) at odd \(b\le201\), a fixed-seed sample at 38 and 127 bits, and the prior long-path example \(8/30179984397\). There are 22,321 stepped positive states and 242 size-capped origins. The caps are 32,000 bits at small starts, 4,096 bits at random starts, and 135,000 bits at the long-path example. Only windows having every required positive state are counted. There are 397 eligible eight-step windows and 20 twelve-step windows. An origin stopped by a cap is unclassified.

Each of 35 nonnegative integer candidates fails even the adaptive version at every tested horizon \(1,2,3,5,8,12\). For example, among the 397 eight-step windows there are 37 with no drop in the numerator, 60 for ordinary continued-fraction tail length, 61 for the nearest-even algorithm, 37 for the continued-fraction matrix trace, and 9 for \(a\,2^{10-\omega_{\le31}(b)}\) with only odd primes counted. These are exact witnesses, without any inference about frequencies on infinite trajectories. See [sweep.log](sweep.log) for the other diagnostics, counts and replayable examples. The modular trace uses \(\left(\begin{smallmatrix}a&(ay-1)/b\\b&y\end{smallmatrix}\right)\) for the centered inverse \(y\) of \(a\bmod b\). The nearest-even count stops at denominator 1. The depth statistic \(v_2(b^2-a^2)\) measures the sum of valuation depths relative to the two slopes \(1,-1\). The search also checks the prime-support inequality underlying \(a/2^{\omega(b)}\) without factoring huge denominators. [local.log](local.log) records the branch tests, sampled weight checks and extremal family.

The obstructions here leave room for costs with a genuine downward dependence on a growing denominator statistic, comparisons across unbounded horizons, or arithmetic information beyond the selected observations. None excludes a single exceptional integer realizing an infinite path.
