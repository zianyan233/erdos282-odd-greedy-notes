# Odd greedy, Round 2 · Legal returns and prime factors of a growing orbit

**Status.** The unrestricted [upstream target](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/282.lean) remains open in this work. I have neither an ordinary integer in the legal return set nor an exclusion of all such integers. I also cannot yet deduce boundedness solely from eventual rises of at most three. There are several sharper results, with different proof dependencies.

| Result | Scope and evidence |
|---|---|
| Integral returns alone have infinitely many positive wandering solutions. Requiring arbitrarily late returns to be integral and prime to 286 restores the exact question for odd starts. | §1. The counterfamily, including two initial legal steps, is checked in Lean. The equivalence is a paper proof. |
| Every infinite tail bounded by **33** eventually follows the original eight phases. For ceilings 34 through 36 there are exactly three possible words in the profinite model. | §1 and [finite graph audit](R2_AUDIT.md). Python certificate and local proofs. |
| The numerator polynomial of \(F^{\circ N}\) has exactly **\(9N\)** distinct irreducible factors. The indicated spectral height tests have strictly positive slack even with overlapping frequencies. | §2 and [adelic proof](R2_ADELIC.md). Paper proofs with a finite nonsquare certificate and rigorous numerical bounds. |
| Every infinite greedy trajectory would have \(\log\operatorname{rad} b_i\sim\log b_i\) and \(\log\operatorname{rad}d_i\sim\log d_i\). | §3. Uses **Theorem B of the abc preprint** as external input, including when the symbols vary. |
| With rises at most three and **unrestricted** \(g_i\), primes \(P<Q\) with \(P>a_n\) sufficiently large and \(P^hQ\mid b_n,\ h\ge1\) must satisfy \(Q>2P^h\) if the trajectory is unbounded. | §4.1. Elementary, including a stronger lower bound on \(Q-2P^h\). |
| At rises at most three, unboundedness requires \(\limsup g_i/a_i^{2/3}\ge(9/2)^{2/3}\). Hence \(a_{i+1}\ge a_i^{1/3}\) at high values suffices for boundedness. | §4 and [growth proof](R2_GROWTH.md). Elementary. The previous constant was \((9/2)^{1/3}\). |
| For \(g_i=O(a_i^\alpha)\), \(2/3\le\alpha<16/(9+\sqrt{129})\simeq0.785939\), unboundedness with rises at most three forces a single dominant prime in **every** late choice, with a bound on the other new primes. | §5. Uses §3 for all late choices. An elementary proof allows \(O_\epsilon(1+\log^*N)\) exceptions to a fixed tolerance. The exponent in the boundedness result is still \(2/3\). |
| For any fixed rise cap \(1\le J\le 1\,002\,000\), even with unrestricted cancellation, an unbounded path would have arbitrarily long runs of the same positive jump. A single persistent prime \(p>J\) bounds the gain in numerator by a constant depending on \(p,J\). | §6. CRT and a finite directed graph on square roots of jumps. For \(J=3\) there is a shorter proof, including a Lean threshold for \(p=5\). |

These contributions are relative to the [first report](THEORY_REPORT.md). No priority claim is intended. [Verification record](verify_r2.log) and [reproduction script](verify_r2.sh) separate the finite checks from the infinite arguments. The three linked supplements are part of the handoff.

### Conventions

Discard the finite initial segment before odd greedy always chooses a fresh denominator, as justified in [Round 1, §1](THEORY_REPORT.md). At a nonterminal step let the reduced state be \(a_i/b_i\), its odd choice \(d_i\) and cancellation \(g_i\). Then
\[
 r_i=a_i d_i-b_i=g_i a_{i+1},\qquad b_i d_i=g_i b_{i+1},
 \qquad 0<r_i<2a_i,\quad (a_i,r_i)=1 .
\]
All \(a_i\ge2\) on an infinite path, \(b_i,d_i,g_i\) are odd, \(g_i<a_i\), and consecutive numerators are coprime and of opposite parity. Write \(s_i=r_i/a_i\) and \(D_i=\log d_i\). We use \(D_i=\Theta(2^i)\), \(\log b_i=D_i+O(i+1)\) and \(D_{i+1}=2D_i+O(i+1)\), directly from \(d_{i+1}=d_i^2/s_i-d_i+s_{i+1}\). All logarithms are natural unless indicated. Limits at high numerator values do not assume \(a_i\to\infty\).

## 1. Which integer problem, and up to which ceiling?

Let \(A=(8,11,16,13,16,11,8,13)\) be cyclic, \(f_i(X)=X(X+A_{i+1})/A_i\), \(F=f_7\circ\cdots\circ f_0\), \(x_j=F^{\circ j}(b)\). Take \(S=\{2,11,13\}\) and \(P_*=2^{10}11^2 13^2\). The sets \(E_N\) impose **all** of the domain tests for \(8N\) steps. The condition \(\Delta b\in E_\infty\) from (16) includes the tests inside each period.

**Counterexample to the relaxed formulation.** For every integer \(k\ge0\),
\[
 b=3533+3221504k
\]
is odd and prime to 286. All intermediate formal values are integers and the returns increase strictly. From \(8/b\) the first two steps really are legal, then the proposed choice at numerator 16 is even. Indeed \(d_0=443+402688k,\ b_1=b d_0,\ d_1=(b_1+16)/11,\ b_2=b_1d_1\). The congruences \(143\mid b_2,\ 3328\mid b_2+13\) give \(b_3\in13\cdot2288\,\mathbb Z\). For \(y_i=b_i/A_i\) the rule \(y_{i+1}=y_i+(A_i/A_{i+1})y_i^2\) preserves \(2288\mathbb Z\), since \(2288=\operatorname{lcm}(A_i)\). This proves the counterexample for all time. See [the kernel proof](proofs/r2_integral.lean).

**Exact repair.** For odd \(b>16\) each of the next two conditions is equivalent to \(\Delta b\in E_\infty\).

* Infinitely many \(x_j\) are integers coprime to 286.
* For arbitrarily large \(j\), \(x_j\) is an integer and the reduced denominator of \((F^{\circ j})'(b)\) is exactly \(P_*^j\).

A negative valuation at any intermediate step persists because \(v_p(f_i(x))=2v_p(x)-v_p(A_i)\) there. At 11 and 13 a positive valuation cannot be lost at the division, since a nonunit input there already has valuation at least two. The dyadic test requires additional casework. At odd indices a positive valuation \(m\) below \(e=v_2(A_{i+1})\) evolves after two steps to \(2m-e\), and \(m\ge e\) stays at least \(m\). The only possible restoration of oddness, \(m=2,e=4\), forces the next odd-index input to be 3 modulo 8 and leads to failure or eventual even returns. For the derivative use the product of \((2b_i+A_{i+1})/A_i\), with four mandatory factors of two upstairs per period and the critical exclusion at 11 in Round 1. [Proposition 1](R2_ADELIC.md) gives every case. Saying a denominator is a unit **at** \(S\) means precisely that those three valuations vanish. Primes outside \(S\) are allowed.

### Extension of the word classification

[The new certificate](experiments/r2_critic_graph.py) starts at 36 with all candidate steps from the reduced equations. Each pass uses the local images of [Round 1, Theorem D](THEORY_REPORT.md). An infinite path in a finite graph eventually stays in a strongly connected component. The code verifies a finite order increasing on every discarded intercomponent edge. Restarting each subsequent filter with all residues at each retained vertex keeps every actual infinite tail. The four passes leave respectively \(71569,117838,64312,11424\) vertices. In the last graph every component is a directed cycle. Its primitive projection to numerator and cancellation is one of four words, up to rotation. The spurious word
\[
 (8,11,16,13,22,23,16,17,32,13)
\]
has \(g=3\) at 32 and fails modulo \(2^{14}\) in one traversal beginning at the first 13. This leaves \(A\) and
\[
 C=(19,20,29,20,19,34,25,34),\qquad
 D=(16,19,32,29,26,23,34,29),
\]
all with \(g=1\). All three have profinite realizations. The [local checks](R2_AUDIT.md) include the critical branches in \(D\). Thus (16) is an equivalence for each ceiling from **16 through 33**. For 34 through 36 the corresponding question is the disjunction of the three legal diagonal problems. The graph proves eventual classification. The procedure of removing intercomponent edges allows arbitrarily long delays before a change of component, so this argument gives no common transient bound of the type in Theorem D. In particular, a nonterminating path with eventual rises at most three must reach at least **37** infinitely often, since every listed cycle contains a larger rise.

At 29, the \(C\) word starting at phase 3 and the \(D\) word starting at phase 0 both project onto \(2^k\) infinite-survivor classes modulo \(29^k\). This gives the phase-specific count \(O(X^{\log 2/\log29})\) and forces aperiodicity of denominator residues at 29 for any ordinary survivor. Conversely the critical phase-6 return of \(D\) at 23 sends every admissible class to 19 modulo 23 and is then nonexpanding on that ball. The whole denominator stream there is eventually periodic modulo every power of 23. This is a concrete failure of a blanket expansion claim at all primes dividing a return denominator.

## 2. Tensor, height and signed-sum tests

The outcome for all three supplied preprints is specific to the constructions tested. None excludes a legal integer, either for \(F\) or for the toy map. The simultaneous and dyadic comparisons give quantitative reasons why several proposed encodings fail. The spectral height paper yields a uniform strict margin for a class of spectral tests after a calculation of the Galois orbits. Full proofs and hypotheses are in [the adelic supplement, §§2–5](R2_ADELIC.md).

### 2.1. Simultaneous and dyadic comparisons

[Simultaneous adelic comparison, Definition 1.2 and Theorem 1.3, pp. 2–3](atg-ref/sim-adelic.pdf#page=2) uses a **single** nonzero placed tensor with algebraic integer entries. There is one geometric functional and a law of local functionals at each prime for which
\[
 0\le\mathcal H(T)-\mathcal P_{\lambda,p}(T),\qquad
 \sum_p\mathbb E[\mathcal H(T)-\mathcal P_{\lambda,p}(T)]
 \le\lambda\,\operatorname{avg}_{\sigma}\log\|\sigma T\|_F .
\]
A point in the Euclidean plane does not select a prime. Every local functional sees every leg. Put \(H_j=\log x_j=\kappa d^j+O(1)\) on the positive increasing tail, with \(d=256\) or 2. For a unit-distance integer matrix of rank \(r\) and nonzero Smith factors \(e_i\), the exact loss at \(p\) satisfies
\[
 L_p=\log\!\left(\frac{r}{\sum_i p^{-\lambda v_p(e_i)}}\right)
 \le \frac{\lambda}{r}\log p\sum_i v_p(e_i).
\]
The product of the Smith factors divides every nonzero maximal minor. This gives the following bounds on loss divided by \(\lambda\log\|T\|_F\), **uniform in** \(\lambda>0\).

| Input of length or side \(m\) | Quantitative obstruction |
|---|---|
| Vandermonde \((x_i^j)\) | \(O(1/m)\) over all primes and \(O(1/m^2)\) over any fixed finite set. The \(k\)-th largest valuation of \(x_j-x_i,\ i<j\), times \(\log p\), is at most \(H_{j-k+1}\) by comparing the two earliest members of the congruent cluster. |
| Hankel \((x_{i+j})\) | \(O(1/m)\) over all primes. Scaling the rows and columns by \(x_{2i}^{-1/2}\) gives a strictly diagonally dominant tail, of rank \(m-O(1)\). |
| Monic cleared iterate coefficient rows | Zero at every prime by the leading-degree triangular minor. For derivatives of the \(F\)-rows, zero at 11 and 13 and loss at most \(4(m-1)\lambda\log2\) at 2. |
| Three-site diagonal with entries \(x_j\) or their monic clearing multiples | \(O(1/m)\) over all primes, for arbitrary positive width. For width \(W\), half the perimeter, the exact loss on entries \(t_j\ne0\) is \(W\log(m/\sum_j p^{-(\lambda/W)v_p(t_j)})\). The unscaled legal returns have zero loss at \(S\). |

[Theorem 13.7, p. 131, (13.12)](atg-ref/sim-adelic.pdf#page=131) gives the cost \(\int (W_0-\beta/r)_+\,d\omega\,dr/r\) at a window \(W_0\), for independent fresh full-ring variables in a common sector at floor zero, fixed finite exponent set, and minimum rescaled valuation \(\beta\) over nonconstant coefficients. Every fixed monic cleared iterate has \(\beta=0\), hence full capacity. A single input conditioned on tree membership, the dependent iterates, and growing degree inside the limit each violate a feature of this proposed application.

[Arithmetic tensor geometry, Theorem 1.1 and Corollary 1.2, pp. 2–3](atg-ref/atg.pdf#page=2) concerns a product of shared indices \(Y\) and approximations \(Y^{\otimes n}=Z_n+G_n+L_n\) with \(Z_n\) dyadic of denominator precision \(b_n\), \(2^{q_n}\mid G_n\) entrywise, \(b_n/q_n\to0\) and \(\|L_n\|_F/\|Y\|_F^n\to0\). The conclusion forces limiting lower value per copy at least the shared-index cost. [Theorem 16.4, p. 79](atg-ref/atg.pdf#page=79) needs other archimedean embeddings with weight \(\rho\) and precision \(\rho Q\ge H/g^4\) for spectral gap \(g\). Over \(\mathbb Q\) there are no such additional embeddings. [Theorem 16.7, pp. 82–83](atg-ref/atg.pdf#page=82) uses one fixed prime, a parameter space, a special approximation, \(P\le H\le P\operatorname{poly}(J)\), \(Q/P\) superpolynomial, and a uniform gap on complex sheets. Here \(J\) is the paper's size parameter. Encoding \(N\) returns directly gives input precision \(10N+2\) bits at 2 and \(2N\log_2 p\) at each odd prime, against size \(\Omega(256^N)\) for arrays containing \(x_N\). The analogous toy ratio is \(O(N/2^N)\). A short initial coordinate by itself supplies no complex certificates. These obstacles also apply to general greedy steps, where no fixed return polynomial or fixed set of three primes is available.

### 2.2. Which conjugates a spectral test can use

Write \(B_i=f_{i-1}\circ\cdots\circ f_0,\ B_0=X,\ c_0=1,\ c_{i+1}=A_i c_i^2,\ U_i=c_i B_i,\ V_i=U_i+A_{i+1}c_i\). The \(U_i,V_i\) are monic integer polynomials, with \(U_{i+1}=U_iV_i\). [Theorem 2 of the adelic proof](R2_ADELIC.md) shows \(V_i\) is irreducible except for \(i\equiv1\bmod 8,\ i\ge9\), when it splits into two irreducibles of equal degree. The split comes from
\[
 13^2\cdot 8(f_0(f_7(X))+16)=(X^2-5X+104)(X^2+21X+208).
\]
The discriminant norm at every preceding inversion is controlled by forward iteration from the critical value modulo \(3,19,29,37,71,89\). Equality of all phase-residue states at offsets 29 and 77 makes [the nonsquare checks](experiments/r2_adelic_galois.py) sufficient at every depth. Including \(X\), this is \(1+8N+(N-1)=9N\) irreducible factors of \(U_{8N}\). It is a factorization theorem, without a claim about the full arboreal group.

**An arithmetic consequence for individual choices.** The numerator polynomials at \(C,D\) have \(8N+1,9N\) irreducible factors respectively. At \(A,D\), every sufficiently late phase-1 choice on a legal infinite path must split as \(uv\) with \(1<u<v,\ (u,v)=1\) and \(u,v\asymp\sqrt{d_i}\). Its larger-to-smaller ratio is within \(O(d_i^{-1/4})\) of \(\{22,11/2\}\) at \(A\), or \(\{76,19/4\}\) at \(D\). For \(A\) the two displayed quadratics at a phase-7 input \(z\) multiply to \(13^2\cdot8\cdot11\,d_i\). Removing those fixed factors leaves the two large integers. A common prime can only be 5 or 7 by subtracting the quadratics, and the phase-7 return at both excludes the offending residue after one cycle. [Theorem 6 of the adelic proof](R2_ADELIC.md) supplies the valuations, the \(D\) computation at 79 and the additional norm tests [checked here](experiments/r2_adelic_split.py). Thus a proof requiring primality at all late steps would already contradict the legal word. The unbounded-growth theorem of §5 has different hypotheses.

[Absolute spectral height, Theorem 1.1, pp. 1–2](atg-ref/spec-height.pdf#page=1) requires a **nonrational** point. With \(c=|\nu_v(x)|,\ d=\min(c,\nu_v(\partial t_v))\), the penalty-adjusted \(b_T=d-(\sqrt{T d_+}-\sqrt{2c-d})_+^2/(T-1)\) satisfies \(\sum n_v b_2<2h_2(x)-0.8588\), or the bound with \(b_3,1.3753\) for totally real \(x\). A simple zero or pole at an unramified place contributes zero. A rational return is outside this statement and has zero coordinate proximity at \(S\) when legal.

[Theorem 2.1, pp. 7–9](atg-ref/spec-height.pdf#page=7) allows rational marks. It uses one finite Galois field, a common determinant-one metric, finitely supported nonnegative target weights in integral unimodular bases, and stepwise integer orders and marks on compact positive frequencies. Conjugate-distributed mark mass \(a(u)\,du/u^2\) and target masses \(n_vw_v\) must put at most half the total on any line. In its notation
\[
 \sum n_v G_v\le\sum n_vw_v h_L(\alpha_v)+\int a h_L(P)\,du/u^2+(C_P+D_P)/2.
\]
For an isolated layer at \(x=uw_v\) the first two gains are \(\min(x/2,c-x/2)\le c/2\) and \(\min(x,d,2c-x)\le c\). The gains for overlapping slots need the correction in (2.2), (2.7).

**Strict margin.** For a hypothetical legal orbit, with any nonzero inverse roots of 0 as marks, orders 1 and 2, standard metric, target \([1:x_{j(p)}]\) constant above each \(p\in S\) and zero weights elsewhere with coordinate flag, the right side exceeds the left by more than \(0.076\int a\,du/u^2\) inside one octave and by at least \(0.045\int a\,du/u^2\) even on \([u_0,3u_0]\) for nonzero mass. Indeed for a nonsplit layer with \(d=2^i\), the sum of weighted proximities is exactly
\[
 \mathcal C=d^{-1}\log(c_i A_i),\qquad h_2(\alpha)\ge d^{-1}\log(c_i A_{i+1}).
\]
This is the norm calculation \(V_i(x_j)=c_i A_i d_{8j+i}\) with the choice a unit at \(S\). There are separate bounds on the two split factors. [Theorem 3 and Corollary 3a](R2_ADELIC.md) prove the real kernel and dyadic overlap bounds. [Rational interval checks](experiments/r2_height.py) verify the numerical margins. The estimates allow arbitrary degree. A single especially close conjugate does not carry the full weight of its prime. Wider frequency ranges, different metrics, higher orders and flags varying between places over a prime remain outside this exclusion.

For \(q=X(X+1)/3\) the layers \(3^{2^i-1}(q^{\circ i}+1)\) are irreducible by a critical orbit of period two modulo 41. A hypothetical wandering integral orbit at fixed target \(b\) gives
\[
 \mathcal C=(1-2^{-i}+2^{-i}v_3(q^{\circ i}(b)+1))\log3,\qquad
 h_2(\alpha)\ge(1-2^{-i})\log3.
\]
The valuation is \(o(2^i)\) by [Hsia–Silverman, Theorem 11](https://msp.org/pjm/2011/249-2/pjm-v249-n2-p04-p.pdf#page=14) at the nonexceptional target \(-1\), or by §3 below applied to the next iterate. The asymptotic finite-place margin \((\log3)/2\) exceeds the real cost \(<0.47\) on a frequency ratio \(3/2\). Whether any integer wanders forever under this toy map while staying integral remains unresolved here. The corresponding target \(\infty\) is exceptional for a polynomial.

### 2.3. Signed short representatives

For classes \(R\bmod Q\), \(H=|R|\), put \(T_R=\sum_{x\in R}(1-H\|x/Q\|)_+\). The evaluation uses \(QT_R\) as an integer, including both signs, so the cancellation in (20) is retained. The [deep sieve](experiments/r2_adelic_trees.py) gives the following results.

* At 13, \(Q=13^k,H=2^k\). Through \(k=23\) the statistic vanishes at \(4,6,8,9,11,15,16,19,20,21\). Among \(17\le b\le10^{10}\), the counts at depths 9 to 13 are \(487,72,8,1,0\). The survivor at 12 is \(4317704077\), which already fails the first block at 11. Survival at 13 alone does not supply ordinary forward iterates.
* Jointly \(Q=4P_*^N,H=512^N/4\). The floors of \(1000 T_R\) at \(N=1,\ldots,6\) are \(1897,92,2614,1854,590,905\), with \(1,1,2,2,0,1\) positive hits. A legal ordinary orbit implies \(\liminf T_R^+/\log N\ge1/\log256\) even counting only positive representatives. There are at least \(\log N/\log256-O_b(1)\) distinct \(x_j\le Q/(NH)\). The reflection \(-11-x_j\) contributes at 13 but fails oddness, explaining the factor of two in Theorem H at 13 alone.
* For \(X(X+r)/p,\ p\ge3,\ p\nmid r\), each of \(0,-r\bmod p\) is a full expanding branch. The tree has \(2^k\) classes modulo \(p^k\). For \(p=3,r=1\) remove the four known preperiodic contributions from \(0,-1,2,-3\). A wandering integer would force \(\liminf T_R^*/\log k\ge2/\log2\), using reflection. The corrected statistic vanishes at depths 39–46. For \(3\le b\le10^6\) the longest integral survival is 33 steps, uniquely at \(326637\).

The joint local counts of Round 1 include boundary factors. The individual densities at \(2,11,13\) for \(E_N\) are \(2^{-6N-3},\ (8/121)^N/2,\ (4/169)^N\). Neither small densities nor finitely many zero masses prove any subsequence bound. For the exact arithmetic underlying the negative tests and the failures of the hypotheses, see [the tables and proofs](R2_ADELIC.md).

## 3. A use of moving divisors that survives changing symbols

**External input.** I read [the repository's scope note](https://github.com/openai/math/blob/main/lean/docs/383.md), the comparator statements, and the linked preprints. This section invokes their stated theorems. I did not check the repository's formal proofs. In particular the comparator files are specifications. They are not imported into the local Lean proofs.

[The abc conjecture, Theorem A, p. 1](https://raw.githubusercontent.com/openai/math/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf#page=1) gives \(c\le\max\{\operatorname{tow}_6(10^{15}N),\operatorname{rad}(abc)^{1+\epsilon}\}\) for positive coprime \(a+b=c\), \(N=1+\lceil1/\epsilon\rceil\), with binary towers. On \(b_i+r_i=a_i d_i\) divide first by \((b_i,r_i)\). This costs \(O(i+1)\) in log height. The resulting lower bound for the log radical is about \(D_i\), while \(\log(b_i d_i)=2D_i+O(i+1)\). It cannot force escape. On the toy step use the same reduction with the fixed signed \(r\), rearranging for positive terms.

For comparison the [EffectiveABC specification, lines 16–31, 59–69](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean#L16-L69) uses \(\eta=\delta/(1+2\delta)\), \(W=2^{\lceil64000/\eta\rceil},\ M=2^{W^{50}},\ T=2^{M^3}\). It states the radical lower bound \(\log\operatorname{rad}(abc)>(1-\eta)\log c\) when \(\log c\ge T\), and multiplier \(3^T\) at exponent \(1+\delta\). The issue above is the leading coefficient even at arbitrarily large height.

[Truncated Vojta, Theorem A, p. 2](https://raw.githubusercontent.com/openai/math/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf#page=2) has \(h_{K_X+D}\le d(F)+N^{(1)}+\epsilon h_A+O(1)\) on a smooth proper integral variety, reduced normal crossings boundary, big \(A\), bounded degree off a proper exceptional set. A polynomial orbit integral on the affine line avoids \(\infty\), for which \(\deg(K+D)=-1\). Adding 0 makes it zero. Adding more marks creates finite contacts at uncontrolled primes. The [relative comparator, lines 285–299](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/UnboundedVojta.lean#L285-L299) still bounds the relative point-field degree over the varying field \(F\). Its error includes \(C[F:\mathbb Q]^u(1+d(F))\) and a relative ramification term. Passing to growing inverse fields does not justify setting these costs to zero. For rational points with **moving** marks the useful statement is the next page of the abc paper.

**Radical theorem.** Taking [The abc conjecture, Theorem B, p. 2](https://raw.githubusercontent.com/openai/math/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf#page=2) as given, any infinite sequence of the reduced steps above satisfies
\[
 \log\operatorname{rad} b_i=(1-o(1))\log b_i,\qquad
 \log\operatorname{rad} d_i=(1-o(1))D_i . \tag{22}
\]
There is no rise bound here. The first assertion, with the iterate in place of the denominator, also holds for any wandering integral orbit of the toy family with integral \(r\) prime to \(p\), and of the formal \(F\), even outside the legal domain, using absolute values.

**Proof.** Fix \(k\ge1\) and start a length-\(k\) word at time \(n\). Write \(a=a_{n+j},r=r_{n+j},g=g_{n+j}\) at relative step \(j\). Clear the partial polynomial \(B_j=U_j/c_j\) by starting from \(U_0=X,c_0=1\) and iterating
\[
 U_{j+1}=U_j(U_j+r c_j),\qquad c_{j+1}=ag c_j^2.
\]
Then \(U_k\) is monic integral of degree \(d=2^k\), with \(\log c_k,\log\|U_k\|_1=O_k(n+1)\) from \(a_i\le 2^i a_0\) and the recursion. Its roots are simple. A critical step takes \(-r/2\) to \(-r^2/(4ag)\), of negative valuation at any prime dividing \(a>1\) since \((a,r)=1\). Such valuations remain negative under every later step. By the chain rule no critical point of the composition can map to zero. The same reasoning works with \(a=p,\ g=1\) for the toy, and with the fixed phases for \(F\).

Apply Theorem B over \(\mathbb Q\) at \([b_n:1]\) to the **squarefree** degree-\(d+1\) binary form \(Y^{d+1}U_k(X/Y)\). Primitivity is automatic. Infinity adds one mark without adding finite contacts. With fixed \(\epsilon>0\) the result is
\[
 (d-1-\epsilon)\log b_n
 \le \log\operatorname{rad}(c_k b_{n+k})+O_{k,\epsilon}(n+1).
\]
Here the theorem permits moving forms of this fixed degree, with error linear in their projective height. Since \(\log b_{n+k}=d\log b_n+O_k(n+1)\), the ratio for \(b_{n+k}\) has limiting lower bound \(1-(1+\epsilon)/d\). Let \(n\) tend to infinity **first**, then \(k\) tend to infinity. The second assertion follows from
\(\log\operatorname{rad} b_{i+1}\le\log b_i+\log\operatorname{rad}d_i\)
and \(b_{i+1}=b_id_i/g_i\). For the positive wandering formal return take words of length \(8k\). A wandering integer orbit leaves every bounded set by distinctness. At sufficiently large absolute value these even-degree maps with positive leading coefficient have positive output. The toy argument is identical. \(\square\)

Thus almost all log mass would come from primes occurring to the first power. Indeed \(e\le2(e-1)\) for \(e\ge2\). Even the primes in \(d_i\) already dividing \(b_i\) contribute only \(o(D_i)\), since their distinct product divides \(g_i\). For the legal word they are absent altogether. This is consistent with an orbit constantly accumulating fresh primes. The bound for fixed \(k\) is short of the full degree by one, and the error constant is not uniform in \(k\). A restriction at just three primes does not fill that gap.

## 4. Unbounded growth, including a restriction without any bound on cancellation

### 4.1. What the first loss forces even when \(g\) is unrestricted

Assume eventual rises at most three and unbounded numerators, and work on that tail. If \(P<Q\) are primes, \(P>a_n\), \(P^hQ\mid b_n,\ h\ge1\), then for sufficiently large \(P\)
\[
 Q>2P^h,\qquad (Q-2P^h)^2\ge(1-1/P)Q. \tag{23}
\]

Here is the reason for the factor two. The short two-prime obstruction from [Round 1, §4](THEORY_REPORT.md) gives a forbidden crossing at \(z\in[P,PQ]\) until one exponent drops. The first loss \(t\) cannot be at \(Q\), since it would cost \(Q^2>PQ>g_t\). Put \(H=P^{h+1}\). If \(z\le2H\), then \(H\mid g_t<a_t<2H\), so \(g_t=H,\ a_{t+1}<4\). On the last stretch above \(H/2\) ending at \(t\), all preceding cancellations are below 8. No prime can disappear there. Pick \(L=3H/4+O(P)\) divisible by \(P\), congruent to 1 modulo 3 and to 2 modulo 5. The first crossing must be \(L-2\to L+1\). The preceding jump \(u\in\{-1,1,3\}\) satisfies \(u d_{\rm prev}^2\equiv3\bmod 2(L-2)\), forcing \(u=3\) modulo 5. Two such consecutive rises force \(3\mid b\) via \(x=b/a\mapsto x(x+1)\bmod 3\). It follows that \(3\mid b_t\) and \(3\mid b_{t+1}\). The next numerator cannot be 3. From 2 the only nonterminal next numerator is 3, again impossible. Therefore \(z>2H\). Keeping the two CRT orientations yields the second inequality in (23), with arithmetic detailed in [the growth supplement, §4](R2_GROWTH.md).

The largest exact prime power \(M_i\parallel d_i\) thus satisfies
\[
 \log M_i\ge(\sqrt{2\log2}-o(1))\sqrt{D_i}.
\]
In fact the powers with base above \(a_0+3(i+1)+O(1)\) pass into \(b_{i+1}\). Ordered by base, each next base exceeds twice the preceding **power**. The log mass of these powers is at most \((\log M_i)^2/(2\log2)+O(\log M_i)\). Smaller bases cost \(O(i\log M_i)\). The same conclusion holds for \(b_i\) with its own log size. With (22) the conclusion holds for the largest **prime** as well. Even this separation still permits many primes to share the mass. A constant factor in prime size becomes only an additive separation in log size.

### 4.2. A stronger boundedness theorem

With the same rise cap and unboundedness,
\[
 \boxed{\limsup_{a_i\to\infty} g_i/a_i^{2/3}\ge (9/2)^{2/3}},
 \qquad
 \liminf_{a_i\to\infty}a_{i+1}/a_i^{1/3}\le 2(2/9)^{2/3}<1. \tag{24}
\]
This proof uses no preprint. The essential advance over Theorem C is that the first composite after a prime gives a new pair of primes with a smaller ratio, even if the composite is completely compatible with the old estimates.

Suppose \(g_i\le C a_i^{2/3}\) at high values with \(1<C<(9/2)^{2/3}\). Write \(D=C^{3/2}\) in this paragraph, \(2/9<\eta<1/D\) and \(\rho=2/(9\eta)<1\). Start with finitely many separated prime pairs \(P<Q\le cP^2\) simultaneously present, \(c=1\). Each first loss lies below \(cH\) and at or above \(H/D\), \(H=P^3\). On the last stretch above \(\eta H\) no prime disappears before the loss, because \(g<2c/\eta<9\). Force 3 in the denominator by the preceding CRT argument and prepare a prime choice after that crossing. At the first subsequent composite \(d_j=ur\), with \(p=d_{j-1}\) prime, the weighted estimate (15) of Round 1 gives a prime \(r>p\) and \(u\ge3\) odd. The choice recurrence gives
\[
 \frac r{p^2}<\frac{a_{j-1}}{u a_j}.
\]
For \(u\ge5\) this is below \(c/(5\eta)<\rho c\). For \(u=3\) the step must precede the loss since \(P\mid d_t\), and \(g_j\ge3\). Now \(a_j>3\eta H/2\), giving \(r/p^2<\rho c\) again. The pair \((p,r)\) is the next input.

Choose \(m\) with \(\rho^m<1/D\). Starting with \(m+1\) pairs accommodates one discarded stretch per round due to an oversized power of three. Common horizons ensure persistence of all new pairs until the next round. After \(m\) rounds the lower and upper bounds on the loss height conflict. [The complete proof, §1](R2_GROWTH.md) gives the uniform counting and disjointness estimates. [Lean checks](proofs/r2_mass.lean) include the cofactor contraction and abstract finite descent. The value in (24) is a lower bound. There is no proof of optimality.

For \(\alpha>2/3\) the lower endpoint becomes \(P^{2/\alpha}/C^{1/\alpha}=o(P^3)\). A fixed relative stretch is no longer guaranteed. In particular a fixed cofactor \(u\) can obey \(p^2/u\ge C^{-1/\alpha}p^{2/\alpha-1}\) at every sufficiently large \(p\). The next section obtains additional information in precisely this regime.

### 4.3. Growing jumps and the audit of A–C

Let \(G(t)>0,\ R(t)=t/G(t)\) both be eventually nondecreasing and tend to infinity, and \(G(\log t)=o(G(t))\). If \(\log g_i\le G(\log a_i)\) at high values, unboundedness requires
\[
 \limsup_{a_i\to\infty}\left(a_{i+1}-a_i-\log_2 R(\log a_i)\right)\ge1.
\]
With (22) and \(G(t)/\log\log t\to\infty\), the right side improves to 2. For \(G(t)=Ct/(\log t)^k\), \(k>0\), this gives a lower bound \(2-\log_2 C\) on the limsup after subtracting \(k\log_2\log\log a_i\). The argument sorts the **loss prices** \((h+1)\log p\) rather than the log sizes \(h\log p\), keeping the factor two saving for CRT costs. [The proof, §2](R2_GROWTH.md) includes the variant for fixed \(J\) using distinct prime divisors of the possible long jumps. For example an odd \(J\) with three distinct prime divisors admits \(m=J-3\) in the exponent \(2/(2^m-1)\) of Theorem B.

[A separate audit, §3](R2_GROWTH.md) found no gap in the signed (11)–(12), the reflected two-prime construction or the cofactor charges. In (11) one must first discard occurrences of primes in \((n^\gamma,Y]\), \(\alpha<\gamma<1\), and telescope the remaining small prime valuations only up to any oversized power. In (12) the signed estimate is
\[
 \sum_{j<n}w_{j-r}\log s_j\ \ge\
 \sum_{j<n}\log s_j-\log 2\,(n-\sum_i w_i).
\]
It uses only the upper bound on \(\log s_j\), since large negative terms help. The taper changes the cofactor coefficient by \(O_m(1/L)\), and the extra cost is \(o(n)\) since the total cofactor log mass is \(O(n)\). Replacing the signed errors by absolute values would lose this step. There is no identified tensor measurement law on a dependent, evolving list of prime powers. The next argument uses many height scales deterministically.

## 5. Dominant primes beyond the boundedness exponent

**Theorem.** Use (22). Assume unbounded numerators, eventual rises at most three, and \(g_i\le C a_i^\alpha\) at high values, where
\[
 2/3\le\alpha<\alpha_*=\frac{16}{9+\sqrt{129}}\simeq0.785939,\qquad
 \beta=2/\alpha-1,\qquad H_i=\max_{k\le i+1}a_k .
\]
For every sufficiently late choice there is a prime \(P_i\) of exponent one such that
\[
 d_i=P_i u_i,\qquad \log P_i\sim D_i,\qquad
 \log P_{i+1}/\log P_i\longrightarrow2. \tag{25}
\]
In addition, for each \(\epsilon>0\), **every** prime \(q\mid u_i\) exceeding \(H_i^{\alpha/\beta+\epsilon}\) is a previous \(P_j\) and occurs to exponent exactly one in both \(d_i\) and \(g_i\). In particular on rises there are no such cofactors. If \(\alpha<(\sqrt{17}-1)/4\) the exponent \(\alpha/\beta\) is strictly below \(1/2\). On any consecutive cancellation-free interval ending at horizon \(n\), at most \(O_\epsilon(1+H_n^{\alpha/\beta+\epsilon})\) choices can be composite, uniformly in its length. This concerns even very late intervals at low relative heights.

### 5.1. The argument at a fixed ratio of logarithms

The mass through time \(i\) of log prime contributions is asymptotically **twice** the mass at time \(i\). If \(x_0,\ldots,x_n\) are nonnegative with \(\lambda x_k\le x_{k+1}\), then
\[
 (\lambda-1)\sum_{k=0}^n x_k\le\lambda x_n.
\]
If \(r\) fits between \(x_n\) and a proposed next log \(y\), with both ratios at least \(\lambda>1\), then \(y\ge\lambda(\lambda-1)\sum_{k=0}^n x_k\). This elementary test already excludes an extra log in the limiting model when \(y\) is at most the accumulated mass and \(\lambda(\lambda-1)>1\), corresponding to \(\alpha<3-\sqrt5\). The finite inequalities and this threshold are [checked in Lean](proofs/r2_mass.lean).

To sharpen the test let \(\beta_0=(1+\sqrt{129})/8\) and fix \(\beta_0<\lambda<\min(2,\beta)\). In a fixed window of times centered at \(n\), ignore primes \(\le n^2\) and list the logs of the distinct prime divisors of each choice. The omitted mass is \(o(2^n)\). All the listed primes persist to the common horizon, as every numerator up to there is \(O(n)\). They cannot recur in a second choice. For any two \(p<q\) in the list the two-prime first loss forces \(p^2\le C(pq)^\alpha\), so \(\log q\ge\lambda\log p\) throughout the window for large \(n\). Also \(D_i/2^i\to\kappa>0\) by summable differences. If (25) fails, normalize by \(\kappa2^n\) along offending centers and pass to a diagonal limit. The logs at relative time \(i\in\mathbb Z\) have mass \(2^i\) by (22), with no mass escaping to small entries because the sorted tail is bounded by a geometric series.

Here is the rigidity of this limit. All individual entries at all times have pairwise ratios at least \(\lambda\) in increasing order. The maximum through time \(i\) is at least \(m2^i,\ m=2(1-1/\lambda)>1/2\), so lies at time \(i\) itself. Write it \(w_i\). An interval \((w_j,w_{j+1})\) contains at most one extra entry since \(\lambda^3m>2\). If occupied, it forces deficit \(1-w_j/2^j\ge1-2/\lambda^2>1/(4\lambda)\). Moreover each occupied interval requires an earlier occupied interval furnishing a substantial part of this deficit. Counting the suppliers over finite ranges shows that, sufficiently far to the left, each occupied index has exactly one substantial supplier, and the unoccupied indices have none. A displacement of one or two times conflicts with spacing. At displacement three or more the supplied fraction is at most \(1/(4\lambda)\). [Lemma 5, including the cutoff and boundary estimates](R2_ADELIC.md), proves the contradiction. Therefore each time has just one entry, yielding (25) and exponent one by size.

The threshold is sharp **for that limiting mass model**. At \(\lambda=\beta_0\), split every third mass \(2^i\) in proportions \(t,1-t\) with \(t=1-1/(4\lambda)=2/\lambda^2\). All other masses are singletons. The extra from \(i+3\) fits after \(t2^i\) with both ratios exactly \(\lambda\). This gives a counterexample to any proposed stronger conclusion using these mass and spacing inequalities alone.

### 5.2. Tracking earlier primes to bound new cofactors

Increase \(C\) to control small values as well. At horizon \(i+1\) write \(H=H_i\). Choose a fixed \(K\) with \(K^2>2^\alpha C\). A prime \(p>K H^{\alpha/2}\) occurring in any preceding choice remains in the denominator until this horizon. A first loss would cost \(p^2>C H^\alpha\). For any two such primes \(p<q\) present, the **shifted** barrier from the current numerator gives
\[
 p^{2/\alpha}\le C^{1/\alpha}(H+3pq),\qquad
 \log q\ge\beta\log p-O(1). \tag{26}
\]
Indeed the first summand on the right is less than half the left side. For late \(j\) with \(P_j>K H^{\alpha/2}\) and \(j+1\le i\), there is no third prime of \(b_{i+1}\) strictly between \(P_j,P_{j+1}\). Applying (26) twice would contradict (25), since \(\beta^2>2\).

Suppose a prime \(q\mid u_i\) exceeds \(H^{\alpha/\beta+\epsilon}\) along a sequence of late times. It persists and lies below \(P_i\). If \(P_j<q<P_{j+1}\), then \(j\to\infty\) and \(P_j\le K H^{\alpha/2}\). Consequently \(\log P_{j+1}\le(\alpha+o(1))\log H\) by (25), whereas (26) with \(q,P_{j+1}\) gives \(\log P_{j+1}\ge\beta\log q-O(1)\), impossible. Thus \(q=P_j\) for an earlier index. Both \(b_i\) and \(d_i\) contain \(q\), so \(q\mid g_i\), with \(q^2>g_i\). If \(q^2\mid d_i\) then \(q^2\mid b_{i+1}\). A first decrease below this power or loss of \(P_{j+1}\) would cost at least \(\min(q^3,P_{j+1}^2)=q^3\) for large \(j\). The shifted barrier would give
\[
 q^{3/\alpha}\le C^{1/\alpha}(H+3qP_{j+1})
 =O(q^{2/\alpha}+q^{3+o(1)}),
\]
again impossible. This proves the asserted exponent and the bound on all new cofactor primes. On a cancellation-free interval a prime can enter at most once. Charge each late composite to one of these new primes, using the maximal horizon height in the interval. This gives the stated count. \(\square\)

A loss of an old prime can still occur at a time vastly later than its arrival. The present result does not turn (25) into propagation of exact primality at the first loss.

### 5.3. Removing the external input outside a sparse set

There is a second, elementary route to the dominant-prime conclusion, using the full prime-power list. For every fixed \(\epsilon>0\), all but \(O_\epsilon(1+\log\log N)\) of the first \(N\) choices have an exponent-one prime of log size \(\ge(1-\epsilon)D_i\) under the rise and cancellation hypotheses of §5, **without** (22).

In a window centered at \(n\) keep exact powers \(q^h>(2n)^4\). Away from \(\mathcal E=\{i\ge1:3^{v_3(d_i)}>i^4\}\) their bases exceed 3. The valuation law gives simultaneous presence at a common horizon. Sort by \(L=(h+1)\ell/2,\ \ell=\log q\), and write \(M=h\ell,\ \delta=L-\ell\). For any ordered pair \(r,s\) the shifted obstruction gives \((\lambda+1)L_r\le\ell_r+\ell_s\) after absorbing constants. Consequently
\[
 L_s-L_r\ \ge\ (\lambda-1)M_r+(2-\lambda)\delta_r+\delta_s .
\]
The masses are geometrically separated. Telescoping bounds all preceding mass by \(\ell_s/(\lambda-1)\), which is particularly restrictive at a repeated power. In the limiting array this forces every positive entry to be simple, so the same real spacing lemma applies. The exceptional times at 3 satisfy \(j\gg i^4\) for successive large \(i<j\), by the cost of a repeat. [The complete argument in the audit, §6](R2_AUDIT.md) controls fixed neighborhoods of those times. It is important that (22) is used to reach **all** late indices by the first route.

In fact [§6.4 of the audit](R2_AUDIT.md) sharpens this to \(O_\epsilon(1+\log^*N)\) exceptions, where \(\log^*\) counts natural logarithms needed to get down to 1. The compactness proof needs negligible omitted 3-power mass only at fixed offsets from the central index. Thus a failure for fixed tolerance lies within a fixed distance of a time \(i\) with \(v_3(d_i)\log3\ge\tau 2^i\) for some fixed \(\tau>0\). Otherwise an offending sequence could be extracted with negligible mass at every fixed offset. A repeat at \(j>i\) requires \(O(j+1)\ge\exp(\tau2^i)\) by the same valuation law. This proves the sharper count, with ineffective constants.

## 6. A single persistent prime and arbitrary negative jumps

The following result is independent of both the external height input and any upper bound on \(g_i\).

**Theorem.** Fix an integer rise bound \(1\le J\le1\,002\,000\). For every \(m\ge1\) there is a finite \(K(J,m)\) such that a segment with \(a_{i+1}-a_i\le J\) and net increase at least \(K(J,m)\) contains \(m\) consecutive **equal positive jumps**. For any prime \(p>J\), a stretch on which \(p\) stays in the denominator therefore has net gain \(<K(J,p)\). In an unbounded trajectory, if \(p^h\mid b_s\), some step before or at the first crossing of \(a_s+K(J,p)\) has \(p^{h+1}\mid g\). In particular
\[
 p^{h+1}<a_s+K(J,p). \tag{27}
\]
The last inequality uses \(g_i<a_i\) at the input to that step. Even with no upper bound on cancellations this restricts every exponent at every time.

### 6.1. Forcing positive jumps in one square class

Fix a desired length \(L_0\) of preceding jumps, and choose a level \(x\) considerably above \(a_s+J L_0\), with \(x>3J(L_0+2)\). We impose finitely many congruences on \(x\) below. At a first crossing from below, the landing lies in \([x,x+J-1]\), the crossing jump is positive, and there are at least \(L_0\) steps available up to and including that jump. All of the last \(L_0\) input numerators lie in \([x-JL_0,x)\) because rises are bounded. These steps have \(g=1\), since their output numerators are \(>2x/3\). This argument allows arbitrary earlier drops.

At any middle numerator \(y=x-s'\) between two of these steps, let the consecutive jumps be \(u,v\). The reduced equations give
\[
 u d_{\rm prev}^2\equiv v\pmod{2y}. \tag{28}
\]
For each possible \(1\le s'\le JL_0\), each odd \(1\le v\le J\), and each possible odd \(-JL_0\le u\le J\) for which \(uv\) is not a square, impose \(x\equiv s'\) modulo a fresh odd prime where \(uv\) is a nonsquare. Then (28) is impossible, since \(uv\) would be \((u d_{\rm prev})^2\) in that field. All congruences can be imposed simultaneously. Working backwards from the positive crossing, all jumps in the selected block must now be positive with the **same** squarefree part \(t\). They have the form \(t a^2\) with positive odd letters \(a\le999\), since \(1001^2>1\,002\,000\).

For clarity on existence of the fresh primes here and below, quadratic reciprocity makes the symbol of a nonsquare integer a nontrivial character on the units of a suitable modulus, for instance 8 times the absolute integer. One can isolate an odd prime to odd exponent by varying that residue and fixing the others, or use the supplementary laws for \(-1,2,-2\). For **two** nonsquares the characters are either identical or independent as order-two characters, hence a common unit class with both signs negative exists. Apply [Dirichlet's theorem on arithmetic progressions, Theorem 18.1](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec18.pdf#page=1). Avoid all primes already used and those dividing \(t\). The construction is finite for fixed \(J,L_0\). No quantitative prime-distribution estimate is needed.

### 6.2. A third and a fourth jump

There are more restrictions than (28). Consider three successive jumps \(t a^2,t b^2,t c^2\) with \(y=x-s'\) just before the last one. Choose an auxiliary prime with \(y=0\) in the residue field, and scale the numerator and denominator residues by \(1/t\). In these units the current denominator is \(-c^2\). The previous numerator was \(-b^2\). Solving the preceding step gives the previous denominator \(B=\pm bc\). At the step before that the denominator \(Z\) must satisfy
\[
 Z(Z-b^2)=-(a^2+b^2)B .
\]
If **neither** integer
\[
 b^4\pm4(a^2+b^2)bc \tag{29}
\]
is a nonnegative square, choose a fresh prime at which both are nonsquares, and impose the corresponding congruence on \(x\). Do this for all forbidden triples, offsets and possible \(t\). Thus the letters can only follow edges \((a,b)\to(b,c)\) passing (29).

The graph after removing constant self-loops still has a genuine obstruction to this argument. The cyclic list
\[
 441,\ 81,\ 63,\ 7,\ 147,\ 147,\ 441
\]
passes every triple test. To eliminate the cycle, consider the four letters \(441,81,63,7\). In scaled units put \(z,w,u,v\) equal to their squares. With \(y=0\) before the last jump, \(B=\pm441\). One sign gives discriminant \(-2821959\), the other \(5859^2\) and two possible preceding denominators \(4914,-945\). The next inverse discriminants \((u+w)^2-4(z+w+u)Z\) at these two denominators are \(-3918815316,885822480\). All three numbers to exclude are nonsquares modulo 41. Use infinitely many primes in the class of 41 modulo eight times the absolute product of the three numbers. Quadratic reciprocity preserves all three signs. Impose the congruences on \(x\) to forbid this four-letter word at every offset for every relevant \(t\).

[The certificate](experiments/r2_jump_graph.py) enumerates both signs of (29) using integer square roots. The square-residue prefilter only skips pairs of impossible signs. There are 13883 edges including 500 constant loops. Split the vertex \((81,63)\) according to whether it was entered from the letter 441, and disallow continuation by 7 in that case. After deleting all constant loops, topological sorting visits all 12153 vertices incident with the retained edges. The maximum path length is 27. These are statements about the entire finite graph, independent of any trajectory length.

Consequently the forced block has at most 27 nonconstant triples. For example \(L_0=28m+30\) ensures a run of at least \(m\) equal letters, since the constant triples occur in at most 28 contiguous groups. Taking \(x\) in the first simultaneous CRT class above both lower bounds gives \(x-a_s\) bounded in terms of \(J,m\). If a stretch has net gain at least that bound, the crossing exists. For \(m=p>J\) the resulting constant jump is coprime to \(p\) and visits a multiple of \(p\), contradicting persistence. This proves (27).

**The shorter case \(J=3\).** A separate [elementary proof and sieve](R2_AUDIT.md) gives \(B_p\le\exp(O(p\log^2 p))\) for the single-prime gain obstruction. Here \(B_p\) bounds the gain under persistence of \(p\), and may be smaller than \(K(3,p)\). The proof forces a short prescribed progression of threes from \(x-2\to x+1\) at \(p\mid x,\ x\equiv1\bmod3\). At \(p=5\), \(x=60\lfloor(a_s+56)/60\rfloor+10\) suffices. Then \(4\mid x-2\), so (28) modulo 8 forces the previous jump to be three and the previous numerator \(x-5\) is forbidden. [Lean proves](proofs/r2_barrier.lean) the general backwards implication under its local congruence hypotheses and the bound \(a_i<a_s+66\) at 5 if cancellations remain below 25 up to that threshold. This estimate is for the prime obstruction, independent of the much larger general construction for long equal runs.

The effect is strongest for small fixed primes. For example on the central part of a stretch \(\eta H\le a_i\le H\) with a fixed positive fraction of \(H\) still to gain and \(2/\eta\le25\), primes \(5\le p\le c\log H/(\log\log H)^2\) are excluded from the denominator for sufficiently small fixed \(c>0\) at rise cap three. The costs of erasing them exceed the allowed \(g<2/\eta\). For a newly acquired very large \(p\), the bound on \(B_p\) is much larger than \(p^2\). Reaching the height needed for a loss is still possible under the estimates.

## 7. Audit, verification and next tests

The [catalogue check](R2_AUDIT.md) covered the titles and abstracts in [openai/math CONTENTS](https://raw.githubusercontent.com/openai/math/main/CONTENTS.md) and the three supplied full papers. I found no advertised general result excluding wandering integral polynomial orbits. I did not read all 752 full manuscripts. The usual integral-point theorem for iterating rational maps, [Benedetto et al., Theorem 21.2](https://www.ams.org/journals/bull/2019-56-04/S0273-0979-2019-01665-6/S0273-0979-2019-01665-6.pdf#page=61), assumes the second iterate is not a polynomial. Both test maps fail that hypothesis. [Round 1](THEORY_REPORT.md) remains unchanged.

**Reproduction.** Run `bash verify_r2.sh > verify_r2.log 2>&1` from the workspace root. The [log](verify_r2.log) includes command lines, exit status, hashes, all deep signed-mass outputs, graph sizes, critical residue checks, the finite jump graph and the upstream commit. The graph certificate at 36 is the memory-intensive part. Input PDFs are the three files under `atg-ref/`. The additional linked abc and Vojta preprints were read as external sources. They are not required to run the checks.

| Evidence | What it establishes |
|---|---|
| [Integral family](proofs/r2_integral.lean) | The rational \(F\)-iterate identity, first two step equations with coprimality and oddness, incompatible third choice, integral intermediate values and strictly increasing integer returns. |
| [One-prime crossing](proofs/r2_barrier.lean) | The two-step square condition, no first crossing under explicit local exclusions, and the numerical threshold for 5. |
| [Mass and descent](proofs/r2_mass.lean) | The finite geometric-sum and intervening-prime inequalities, the simpler threshold \(3-\sqrt5\), contraction of the cofactor ratio and finite iteration of an abstract collection implication. |
| [Python checks](verify_r2.sh) | Exact modular and integer enumerations, rational bounds for the spectral margins, and selected arithmetic regressions. These do not verify infinite quantifiers by themselves. |
| Paper arguments | The complete classification, norm induction, analytic margins, growth theorems, limit-array argument, moving-divisor application and general jump theorem. The abc theorem is an external dependency only where indicated. |

The [Lean checker](proofs/check_r2.sh) ran against commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1, using `flock /tmp/math-sprint-lean-build.lock lake env lean ...`. Its 14 printed declarations use only `propext`, `Classical.choice` and `Quot.sound`. The three new proof files have no `sorry`, `admit`, `native_decide` or added axioms. Printing the type of `Erdos282.erdos_282` is only a check of the intended target.

### Questions for a third session

1. **Can the joint positive count be small infinitely often?** It would suffice to exhibit an \(\epsilon>0\) and unbounded \(N\) with fewer than \((1/\log256-\epsilon)\log N\) positive legal classes below \(16\cdot40898^N/N\). The toy analogue removes the four preperiodic contributions. A bound at one fixed frequency or an estimate averaged over translations misses the specified center. A useful first test is a signed estimate on a growing block of depths with a fixed center.
2. **Can a spectral test use several separated frequency bands and select different target lines over the same prime?** For a proposed test, specify the conjugate weights, verify stability and compute the actual overlap charge. The norm identities and §2.2 give a numerical baseline that a new construction must improve. Any such collection within a factor of three in frequency with the orders, marks, metric and flags of Theorem 3 has positive slack even at unbounded degree.
3. **Can a first loss be forced to involve more than a small cofactor?** With \(g\le C a^\alpha\) and \(\alpha<(\sqrt{17}-1)/4\), the new primes in the cofactor on a rise are smaller than \(H^{1/2-\epsilon}\) for some \(\epsilon>0\). The next target is to exclude reusing an old \(P_j\) in a choice just before or at a first loss, using its fixed residue in \(b_i\) as well as the size bound. Purely numerical spacing has the explicit countermodel of §5.1.
4. **Can the single-prime obstruction be made smaller than the price of erasure?** A gain bound \(B_p=o(p^2)\) for \(J=3\) would be decisive. Indeed (23) gives a prime power \(p^h\parallel d_i\) of log size \(\gg\sqrt{D_i}\). To ensure large **base** \(p\) without external input, take late indices outside the sparse oversized powers of three in §5.3. Then \(p>3\), the power enters \(b_{i+1}\) unchanged, and \(a_{i+1}=O(i)\) is negligible beside it. For bounded \(p>3\) use the fixed finite bound (27), and for growing \(p\) use the proposed \(o(p^2)\). Both contradict the necessary price \(p^{h+1}\). The proved exponential bound is far from this scale.

The original integer intersection and unrestricted termination are still the decisive unresolved questions.
