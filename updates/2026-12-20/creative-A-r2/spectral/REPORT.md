# A simultaneous local information inequality for odd greedy

**Scope.** These are paper arguments. They concern the full varying-numerator, varying-cancellation process in the profinite completion. A Haar-null exceptional set can contain ordinary integers. Neither an individual integer start nor the original Lean target is decided here.

The main result is a joint finite-place bound, (6) below. Estimate (4) permits the process to choose the observed word adaptively. Theorem 2 gives a rational critical recurrence obstruction to positive-measure periodic words with no open cylinder. Theorem 3 constructs a finite transfer matrix with a spectral gap under a checkable critical escape condition.

## 1. The input distribution and the precision variables

Fix a positive numerator \(a_0\). Sample \(B_0\) from Haar measure on \(\widehat{\mathbb Z}=\prod_p\mathbb Z_p\), conditioned to be odd and coprime to \(a_0\). Equivalently, the components are independent, with the uniform unit law where required. At each positive step use

\[
 C\equiv a-B\pmod{2a},\quad 0\le C<2a,\qquad d=(B+C)/a,
 \quad g=\gcd(C,d^2),\qquad
 a'=C/g,\quad B'=\frac{B(B+C)}{ag}.
\]

Stop on \(C=0\). The gcd with a nonzero ordinary integer uses only its finitely many prime divisors. We always have \((C,a)=1\), so \(\gcd(C,d^2)=\gcd(C,Bd)\), and \((B',a')=1\). In the nonterminal case \(d,g,B'\) are odd. At an ordinary positive integer input with \(B>2a\), these are the unrestricted greedy equations. The profinite calculation does not need an order on the denominator.

Write \(v=v_p\), \(s=v(B)\), \(e=v(a)\) locally, suppressing the index. Define

\[
 q=\max(0,v(B+C)-s),\qquad
 k=\max(0,v(2B+C)-v(B+C)).
\]

They cannot both be positive. Indeed, for \(q>0\) one has \(v(2B+C)=s\). For \(v(B+C)<s\), \(v(2B+C)=v(B+C)\). Consequently

\[
 v\left(\frac{2B+C}{B+C}\right)=k-q,\qquad q\ge e.
\]

The latter follows from \(s=0\) if \(e>0\). At 2 one has \(q=e\) because \(d\) is odd. In reciprocal coordinates the displayed quotient is the relative derivative \(BF'(B)/F(B)\) of the step \(F(B)=B(B+C)/(ag)\) with the word held fixed. Large \(k\) measures proximity to the critical point at the scale of \(B+C\).

Write \(E_p(n)=\sum_{i<n}e_i\), \(K_p(n)=\sum_{i<n}k_i\) and \(G_p(n)=\max_{i<n}v_p(g_i)\). The variables implicitly require \(n\) nonterminal steps. Components equal to 0, \(-C\), or \(-C/2\) can be omitted from the probability calculation. For each finite word every iterate is a nonconstant polynomial in the initial local coordinate, and the exceptional preimages form a countable union of finite sets.

### Exact local law

At a prime under observation, read \(s\) and the first unit digit of \(B_0\). Conditional on the readings, \(B\) is uniform on a relative ball \(b(1+p^h\mathbb Z_p)\), with \(h=1\) initially. Always maintain such a law. To determine \(C\), read

\[
 m=\begin{cases}
 (e-h)_+ & p\ne 2,\\
 (e+1-h)_+ & p=2
 \end{cases}
\]

extra digits. Whenever these are needed \(s=0\). Each read is uniform and a prescribed \(C\) fixes those digits. Conditional on the values, determine the exact valuation of \(B+C\) and of \(2B+C\) to the extent needed for \(q,k\). Refine the input relative precision to

\[
 H=\max(h,q+1,k+1).
\]

This is at least \(h+m\). Modulo this ball \(q,k,s,v_p(d),v_p(g)\) are fixed. Conditional on the refined ball the output is uniform on the relative ball of precision

\[
 \boxed{h'=H+k-q.} \tag{1}
\]

Indeed at a representative \(b\), put \(y=b(1+p^Hu)\). Then

\[
 \frac{F(y)/F(b)-1}{p^{h'}}
 = \frac{2b+C}{b+C}p^{H-h'}u+
   \frac b{b+C}p^{2H-h'}u^2.
\]

The first coefficient is a unit and the second divisible by \(p\), since its valuation is at least \(H-k\). The secant is a unit for every pair of inputs. This gives a permutation at every finite level and preserves Haar measure. This argument also handles the dyadic critical case, at the possible cost of reading a redundant digit.

To monitor finitely many primes simultaneously one can condition on the entire initial coordinates at all other primes. The choice of \(C\) then requires only the indicated digits at the observed primes. After fixing them and computing \(C\), each refinement is local. The local valuations determine \(g\) jointly, and each output is obtained by applying (1) with that common, now fixed, \(g\). The conditional law remains a product of the indicated uniform balls. No re-randomization of an iterate is assumed.

There are three updates.

* For \(q,k<h\), the change in precision is \(k-q\).
* For \(k\ge h\), the critical refinement gives \(h'=2k+1\), a gain at most \(2k\).
* For \(q\ge h\), the precision becomes 1. Call such a step a reset and count it in \(R_p(n)\).

These cases give two deterministic inequalities by summing (1), since the initial precision is 1 and the final precision at least 1. Write \(M_p(n)=\sum_{i<n}m_i\). For every integer \(T\ge1\),

\[
 \sum_{i<n}\min(T,q_i) \le 2K_p(n)+T R_p(n),\qquad
 E_p(n)-2K_p(n)\le
 \begin{cases}
 M_p(n)+R_p(n)&p\ne2,\\
 M_2(n)&p=2 .
 \end{cases} \tag{2}
\]

For the second inequality the only unaccounted cost at a reset is \(e+1-h\). This is at most \(m+1\) for odd primes and equals \(m\) at 2. These are precision identities at each path where the variables are finite, including ordinary integer starts. The next probabilistic step requires Haar input.

## 2. Resets at odd primes can permanently remove a source of digits

Let \(p\) be odd. After the digits for \(C\) have been read, whether the current step is a reset is already known. If \(e\ge h\), then \(q\ge e\). If \(e<h\), testing \(B+C\equiv0\pmod{p^{s+h}}\) suffices. On a reset,

\[
 q=\max(e,h)+\rho,\qquad
 \Pr(\rho\ge t)=p^{-t}\quad(t\ge0). \tag{3}
\]

For \(e\ge h\) the unseen part of \(B+C\) is uniform in \(p^e\mathbb Z_p\). For \(e<h\) it is uniform in \(p^{s+h}\mathbb Z_p\). The value \(q>0\) implies \(v(C)=s\), \(v(d)=s+q-e\), and \(v(g)=s\), hence \(v(B')=s+q-e\ge\rho\).

Fix an integer \(L\ge0\). Once \(s>L\), as long as \(v(g)\le L\) it is impossible to have \(v(C)>L\). Indeed \(a\) is a unit and then \(v(d)>L\) would give \(v(g)>L\). Thus \(v(C)\le L<s\), and \(v(d)=v(g)=v(C)\). The new valuation is still \(s\), and \(q=k=e=0\). This proves permanent exclusion of further resets during the bounded-cancellation prefix.

For each observed odd prime, we may use an independent sequence of samples from (3), consuming one on each reset. This follows from the product law above. The leading nonzero digit after a geometric run and any other refined digits can be sampled separately. In particular, these sequences are independent of the uniform digits used to choose \(C\), even though the moments at which samples are used are adaptive. Let \(N_p\) be the index, starting at 1, of the first sample exceeding \(L_p\). These independent variables have \(\Pr(N_p\ge r)=\eta_p^{r-1}\), \(\eta_p=1-p^{-(L_p+1)}\). Every prefix on which \(G_p(n)\le L_p\) has \(R_p(n)\le N_p\).

**Theorem 1, adaptive version.** Fix any finite set \(S\) of odd primes, any \(L_p\ge0\), and integers \(T_p,r_p\ge1\). Put \(Q_{p,T}(n)=\sum_{i<n}\min(T,q_i)\). Then

\[
 \Pr\left(\forall p\in S\ \exists n_p:\quad
 G_p(n_p)\le L_p,\quad Q_{p,T_p}(n_p)-2K_p(n_p)\ge T_pr_p\right)
 \le \prod_{p\in S}\eta_p^{r_p-1}. \tag{4}
\]

Indeed the event forces \(N_p\ge r_p\) for every \(p\) by (2). The horizons need not match. For \(T=1\), \(Q\) dominates the number of steps with \(p\mid a_i\). The estimate needs no numerator ceiling, assumptions on other primes, or fixed future word.

Almost surely on infinite trajectories, simultaneously for every odd prime \(p\) with \(\sup_i v_p(g_i)<\infty\), only finitely many resets occur. The untruncated ordinary and critical updates then give

\[
 \sum_{i<n} v_p(a_i) \le \sum_{i<n} q_i \le 2K_p(n)+O_{p,\mathrm{path}}(1). \tag{5}
\]

In particular every odd prime recurring in the numerators under this cancellation condition has infinitely many critical encounters. For a bounded infinite path there must be at least one such odd prime, since numerator parity alternates and a numerator 1 is terminal. Statements here concern the measure of exceptions, and make sense even if the entire infinite-trajectory event is null.

### Incorporating word complexity and the prime 2

Let \(\mathcal W\) be any finite collection of prescribed length-\(n\) words of pairs \((a_i,C_i)\), and \(b_p\ge0\) integer thresholds. Set

\[
 \omega_{p,L_p}(b)
 =\mathbb E\, p^{-(b-N_p)_+}
 =\begin{cases}
 1 & b=0,\\
 \eta_p^{b-1}+(1-\eta_p)\displaystyle\sum_{j=1}^{b-1}\eta_p^{j-1}p^{j-b} & b\ge1 .
 \end{cases}
\]

**Theorem 1, word version.** For the same \(S\) and \(L_p\),

\[
 \begin{split}
 &\Pr\left(w_n\in\mathcal W,\quad
 E_p(n)-2K_p(n)\ge b_p\ (p\in S\cup\{2\}),\quad
 G_p(n)\le L_p\ (p\in S)\right)\\
 &\hspace{15mm}\le |\mathcal W|\,2^{-b_2}\prod_{p\in S}\omega_{p,L_p}(b_p). \tag{6}
 \end{split}
\]

To prove it, prepare independent uniform digit sequences for the \(m\)-digit reads, separate from all auxiliary randomness. Fix every other random sequence, including the reset samples. For one prescribed word the required fresh digits are now forced sequentially. Until a mismatch, the number to read at the next step is determined by the preceding readings. By (2), success requires at least \(b_2\) such bits and \((b_p-N_p)_+\) such base-\(p\) digits. The probability is at most the corresponding product of inverse alphabet sizes to these powers. Average over the independent \(N_p\) and sum over the words.

For instance, if a word class has \(\log |\mathcal W_n|=o(n)\), almost surely no infinite path with prefixes in that class for all large \(n\) has \(\limsup (E_2(n)-2K_2(n))/n>0\). This follows by applying (6) with \(S=\varnothing\), any positive rational linear threshold and summing the probabilities. For one specified infinite word the dyadic deficit is bounded above almost surely on its event, by the same fresh-digit argument up to the first crossing of each threshold.

**Relation to the supplied tensor framework.** The simultaneous comparison in [Simultaneous adelic comparison, §1.2](../atg-ref/sim-adelic.pdf#page=3) and its independent full-ring input calculation in §13 motivated separating transmitted digits from finite-place losses. Equations (4) and (6) use a direct probability construction. They make no inference from a full-ring theorem about dependent orbit entries. In particular, a large difference in size between the initial integer and a late denominator supplies no contradiction to (6). The forced digits are adaptive functions of the original coordinates, and one fixed integer need not be typical.

## 3. Positive-measure periodic words and recurrent rational critical points

The next criterion uses absolute ball precision and applies at **every** prime. It is independent of (4)–(6).

Take a periodic word of length \(l\) with positive integers \(a_i,g_i,C_i=g_i a_{i+1}\), \(0<C_i<2a_i\), indices cyclic. For a fixed prime \(p\), set

\[
 F_i(z)=z(z+C_i)/(a_i g_i),\quad c_i=-C_i/2,
 \quad D_i=v_p(a_i g_i).
\]

At phase \(i\) impose any clopen test \(U_i\subseteq\mathbb Z_p\). The actual tests are of this kind. They require a unit denominator if \(p\mid a_i\) or \(p=2\), the integrality of \((z+C_i)/a_i\), its oddness at 2, and the prescribed exponent of the gcd. Each uses finitely many residues. Let \(K_i\) be the compact set of inputs passing all tests from this phase onward, including the requirement that every iterate belong to \(\mathbb Z_p\). Write \(P_j=F_{j+l-1}\circ\cdots\circ F_j\).

**Theorem 2.** If \(K_0\) has positive Haar measure and empty interior, some rational critical point \(c_j\) belongs to \(K_j\) and is recurrent under the phase return. There are positive \(m_r\to\infty\) such that

\[
 P_j^{m_r}(c_j)\longrightarrow c_j\quad\text{in }\mathbb Q_p.
\]

It cannot be periodic. Along the real rational orbit, \(x_i=z_i/a_i\) satisfies \(x_{i+1}=x_i+(a_i/C_i)x_i^2\), so from \(x_j<0\) it strictly increases at the first step and never decreases.

**Proof, the absolute precision process.** Start with uniform input on \(\mathbb Z_p\). At a current absolute Haar ball \(z+p^h\mathbb Z_p\), refine first to precision at least a fixed \(A\ge1\) which resolves every \(U_i\) and satisfies \(A>\max_i D_i\). Reject a failed test. Denote the precision after this refinement by \(h_i\), and put \(w_i=v_p(2z_i+C_i)\) at the actual orbit point. Refine further to \(\max(h_i,w_i+1)\), dropping the null case of an exact critical hit. The precision after applying \(F_i\) is

\[
 h_{\mathrm{out}}=\max(h_i,w_i+1)+w_i-D_i . \tag{7}
\]

Indeed the linear coefficient of the normalized increment is a unit and the quadratic coefficient divisible by \(p\), exactly as in (1). All conditional output balls are Haar. Each finite accepted branch comes from a nonempty open set of initial points, since only finitely many congruences have been read.

Almost every surviving path has \(h_i\to\infty\). For any fixed precision bound there are only finitely many phase and ball pairs at or below it. An encountered ball cannot be entirely in \(K_i\), since its branch would give an open subset of \(K_0\). By closedness, a positive proportion of the ball fails some test within finitely many steps. Among the finite pairs take a common positive lower proportion and a common finite horizon. At repeated visits spaced by more than that horizon, the conditional probability to avoid rejection decays geometrically. Taking the union over all bounds proves the assertion.

Select a surviving path with this divergence, avoiding the countable null exceptions. Eventually the refinement to \(A\) is unnecessary, since \(h_{\mathrm{out}}\ge h_i-D_i\), and (7) gives \(h_{i+1}\) itself. Infinitely many indices have \(w_i\ge h_i\). Otherwise there would be no further refinements or tests splitting a sufficiently late ball, so its whole initial branch would survive.

**Proof, tracing the critical points.** Consider phases \(j\) for which there exist a fixed integer \(d\ge0\) and arbitrarily large \(i\equiv j\pmod l\) with \(w_i\ge h_i-d\). This is a nonempty finite set of phases. Along such a subsequence \(z_i\to c_j\), whence \(c_j\in K_j\) by closedness.

For each such phase we produce an outgoing edge to another such phase. Choose its \(d\) and the corresponding indices. Starting at each \(i\), compare the actual forward orbit with that of the exact \(c_j\) in the same phases. Write \(\delta_t\) for the valuation of the difference at time \(t\) and \(u=v_p(2)\). Completing the square gives

\[
 \delta_{i+1}=2(w_i-u)-D_i\ \ge\ h_{i+1}-D,
 \qquad D=\max(1,d)+2u .
\]

Let \(t>i\) be the first subsequent index with \(w_t\ge h_t-D\), which exists by the infinitely many refinements above. Until then, if \(\delta_s\ge h_s-D\), we have \(\delta_s>w_s\). The secant identity gives \(\delta_{s+1}\ge\delta_s+w_s-D_s\ge h_{s+1}-D\) by (7). Thus the critical orbit at time \(t\) lies within valuation at least \(h_t-D-u\) of \(c_{t\bmod l}\). This bound tends to infinity. Pass to a subsequence where the terminal phase is fixed. That phase belongs to our finite set, and its critical point is in the closure of the strictly positive forward orbit of \((j,c_j)\) in the space of phase and coordinate.

Following edges produces a cycle. Membership in the closure of the strictly positive forward orbit is transitive for a continuous map, by continuity of every fixed positive iterate. Hence some \((j,c_j)\) lies in its own positive orbit closure. The strict real inequality above rules out an exact positive return. Approximating return times therefore tend to infinity, and must be multiples of \(l\). This proves the theorem.

**Arithmetic consequence.** A fixed periodic word with positive profinite Haar measure gives either an open family of ordinary integer starts, or a recurrent, nonperiodic **rational** critical orbit at some prime. Indeed only finitely many primes enter the local tests and denominators of the maps. If every local survivor has interior, the Chinese remainder theorem gives an arbitrarily large positive \(B_0>2a_0\) realizing the entire word. Starting that small in the remainder ensures the choices strictly increase and no used label interferes. If a local survivor has empty interior, apply Theorem 2. The same consequence holds for an eventually periodic word by dropping its transient. Under a finite prefix the preimage of a Haar-null target is Haar-null, since a nonconstant polynomial is a local similarity off its finitely many critical points, as seen by the same secant calculation.

This implication does not exclude the recurrent alternative, and zero Haar measure still allows isolated integer starts.

## 4. From critical escape to a finite transfer matrix

Here is a deterministic version at an odd prime. It uses the actual local tests and assumes \(g_i\mid C_i\), \((a_i,C_i)=1\) as for reduced ordinary trajectories. Write

\[
 w_i=v_p(2B_i+C_i),\quad D_i=v_p(a_i g_i),\quad
 J_0=0,\quad J_{i+1}=J_i+w_i-D_i,\quad T_i=w_i-J_i .
\]

We use only segments with finite \(w_i\). A legal step requires \(B_i\) integral, a unit when \(p\mid a_i\), \(d_i=(B_i+C_i)/a_i\) integral, and the prescribed gcd exponent. Equivalently one can test the first three conditions, integrality of \(B_{i+1}\), and its being a unit if \(p\mid a_{i+1}\). Indeed \(v_p(B_i d_i)\ge v_p(g_i)\) then holds, with equality whenever \(v_p(C_i)>v_p(g_i)\).

**Record lemma.** If \(T_i\ge T_j\) for every \(i\le j\le i+m+1\), the exact critical point \(c_i\) passes the next \(m\) local steps, including the output coprimality test.

To see this, the difference valuation \(\delta_j\) between the critical orbit and the given one starts at \(w_i\), since \(p\) is odd. Inductively \(\delta_j\ge J_j+T_i\ge w_j\). The secant identity propagates the first inequality to \(j+1\), since its numerator has valuation at least \(w_j\). At each \(j\le i+m\) the estimate gives \(\delta_j\ge 0\) and also \(\delta_j\ge D_j-w_j\), by using \(J_{j+1}+T_i\ge0\). If \(p\mid a_j\), then \(B_j\) is a unit and \(B_j+C_j\equiv0\pmod p\), so \(w_j=0\). Hence \(\delta_j\ge D_j\ge v_p(a_j)\), which preserves both the unit test and divisibility by \(a_j\) over \(\mathbb Z_p\). All the stated tests follow.

**Theorem 3.** Suppose a fixed periodic word at an odd prime has the following finite certificate. At every phase the exact critical point fails within \(m\) local steps. Then the local survival probabilities for length \(n\) decay exponentially. One can explicitly construct a finite substochastic transfer matrix of spectral radius strictly below 1 which counts finite paths after removing finitely detectable failures. Every individual infinite local trajectory, if any, satisfies

\[
 J_n\le W-\lfloor n/(m+1)\rfloor
\]

for a computable finite \(W\). Thus the absolute value of its derivative grows exponentially at that prime. The derivative conclusion is pointwise.

**Proof.** Replace each initial local test by the clopen test of passing the next \(m\) steps. These stricter tests preserve the infinite paths and require only finite residues by continuity on the compact input set. They exclude a ball about each critical point. Thus \(w_i\le W\) on these tests for computable \(W\). Empty test sets can be treated as immediate eventual failure. Put \(L=m+1\).

On any segment passing the stricter tests at all indices \(0,\ldots,n\), the record lemma forces a strictly larger \(T\) within the next \(L\) positions from every index \(i\le n-L\). Starting at 0 yields a sequence of indices \(i_r\le rL\) with \(T_{i_r}\ge T_0+r\) for \(0\le r\le\lfloor n/L\rfloor\). A maximum of \(T\) on \([0,n]\) must occur after \(n-L\). Let \(W_0\) denote the initial bound on the \(w_i\) and enlarge \(W\) to \((L+1)W_0\). If the maximum occurs at \(j\), then \(J_j=w_j-T_j\le W_0-\lfloor n/L\rfloor\) and \(J_n\le J_j+(n-j)W_0\le W-\lfloor n/L\rfloor\). This works from every starting phase.

Choose a fixed precision \(A>\max(W,\max_i D_i)\) resolving every stricter test. Start on each accepted ball of depth \(A\) and include the phase in its state. Map a current ball of precision \(h\ge A\) forward. Its image is the full Haar ball of precision \(h+w_i-D_i\) by (7). If the depth drops below \(A\), split into its uniformly weighted depth-\(A\) subballs. Discard failed tests. All other moves are deterministic. From an initial depth \(A\), before a new split, the depth after \(n\) steps is \(A+J_n\), so every encountered depth is at most \(A+W\). There are finitely many states, and the rational substochastic transition matrix is effective.

If a reachable closed class lost no mass, an entire state ball would survive forever. This is impossible. Start from any surviving ball of absolute depth \(h_*\). Whenever a surviving ball of depth \(h\) contains no critical point, \(w_i<h\) since \(p\) is odd. Its image is exactly a ball of depth \(h+w_i-D_i\) by the secant formula. It is integral, since every point in the ball survives, and it also survives forever. If any image contains a critical point this contradicts the escape hypothesis. If none does, the depth of the whole image is always \(h_*+J_n\), which eventually becomes negative. This proves that no surviving ball exists.

Every reachable state therefore has a positive-probability path to loss. Finiteness supplies a common finite horizon and a positive lower bound on the chance of loss by that horizon. Some power of the matrix has maximum row sum strictly less than 1, giving the spectral gap and exponential decay. A segment passing the original tests for \(n\ge m\) steps passes the stricter tests for \(n-m+1\) positions, so the same exponential conclusion holds for the original tests.

**Nonperiodic extension.** Fix a finite alphabet of legal triples \((a_i,g_i,C_i)\), an odd prime, and \(m\). Allow any infinite word with consistent successive numerators in which the critical point at each position fails within the next \(m\) steps. There are constants \(C<\infty\), \(0<\lambda<1\), effective from these data, such that the measure realizing the first \(n\) letters of **each** such word is at most \(C\lambda^n\), uniformly. The same pointwise derivative estimate holds.

Indeed, the possible blocks of length \(m\) form a finite list. All the strengthened tests, \(W,A\) and the preceding depth bound work simultaneously, as does the argument excluding a whole surviving ball. The finite matrices now depend on the current block and its successor. Use depth states \(A\) through \(A+W\), dropping any transitions outside the allowed depths. This does not alter any orbit of balls started at depth \(A\) and passing the tests, by the uniform estimate after every split. There is a common block length at which every allowed matrix product has maximum row sum below 1. Otherwise, by finiteness of the starting states and a nested subsequence of words, there is one starting ball and an infinite allowed sequence with no mass lost in any finite product. Every split is finite with strictly positive branch weights, so the entire ball survives, a contradiction. A length giving strict contraction can be found by enumerating finite words with the overlap and critical-failure conditions and checking the finite products. Taking the maximum norm at that length proves the exponential claim.

Consequently a family of such words with subexponentially many length-\(n\) prefixes is Haar-null even if the words vary with the initial input. This is a uniform operator bound under the finite critical test. It does not assert that every possible odd-greedy word admits such a test.

**Example at one place.** Take numerators \(4,5\) repeating with \(g=1\), and only the prime 5. This example tests the local mechanism. At the first phase the next denominator is \(B(B+5)/4\), and the second phase requires that denominator to be 1 modulo 5. Thus the first phase has exactly the two residue classes \(2,3\). Both critical points fail within two steps. Each allowed first residue ball maps isometrically onto the ball \(1+5\mathbb Z_5\) and the next map \(B(B+4)/5\) maps this ball bijectively onto \(\mathbb Z_5\). The two-step survival mass is therefore exactly \(2/5\) per repetition. The local survivor is nonempty, illustrating why a spectral gap does not exclude individual trajectories.

## 5. Finite audit

Run `python3 spectral/check.py`. The script checks (1), both bounds in (2), the reset and permanent-exclusion arithmetic, and absolute-ball secants for (7) by integer and rational arithmetic. It includes nontrivial cancellations and dyadic critical refinements. It also compares direct enumeration of early prefixes with the claimed joint bounds and verifies the transfer example in Theorem 3. The infinite quantifiers and measure arguments above are paper proofs.
