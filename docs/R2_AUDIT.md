# Round 2 audit, certificates and one-prime crossings

The main distinction for the return map is that integral values can arise by passing through a nonunit branch. The distinction persists even when the starting denominator is a unit at all three places and the first two choices satisfy every greedy condition. For actual legal paths the original classification extends to ceiling 33. Ceiling 34 admits two further words over the profinite integers. No diagonal integer in any of the three infinite legal sets is produced here.

## 1. A wandering arithmetic progression outside the legal domain

Put \(A=(8,11,16,13,16,11,8,13)\), use cyclic indices and let
\[
 b_{i+1}=b_i(b_i+A_{i+1})/A_i,\qquad F(b_0)=b_8 .
\]
For **every** integer \(k\ge0\) set \(b_0=3533+3221504k\). Then \((b_0,286)=1\) and \(b_0>16\). The first two choices are legal and reduced. Indeed
\[
 d_0=443+402688k,\quad b_1=b_0 d_0\equiv1565119\pmod{402688},
 \quad d_1=(b_1+16)/11\equiv142285\pmod{36608}.
\]
Here \(d_0,d_1\) are odd, \(b_1\equiv6\pmod{11}\), and
\(b_2=b_1d_1\equiv13299\pmod{36608}\) is odd. The formal third choice \((b_2+13)/16\) is even. Nevertheless
\[
 b_3=13\cdot2288\cdot(b_2/143)\cdot((b_2+13)/3328)
\]
is integral with both quotients integral. For any cyclic word of positive integers and any common multiple \(L\), each map sends \(A_i L\mathbb N\) into \(A_{i+1}L\mathbb N\), since the new multiplier of \(A_{i+1}L\) is \(t+A_i(L/A_{i+1})t^2\) at input \(A_iLt\). Take \(L=2288\). All subsequent formal iterates are integral, and \(b_i/A_i\) strictly increases on positive inputs. Thus the returns \(F^j(b_0)\) are strictly increasing integers.

The formalization in [r2_integral.lean](proofs/r2_integral.lean) defines the actual rational maps and identifies their iterates with the eight-step subsequence. It verifies the first two odd-choice equations and coprimality, the obstruction on the third, the moving lattices, and strict monotonicity and integrality of every return. For the identification of the first two choices with the fresh greedy rule, the defects satisfy \(0<11<16\) and \(0<16<22\), and the initial reciprocal exceeds 2. No identification of the later formal orbit with a greedy run is possible.

## 2. One-prime crossing obstruction for rises at most three

Work with the reduced tail equations and hypotheses of Session 1, with \(a_{i+1}\le a_i+3\). Cancellation factors may be arbitrarily large. For two consecutive steps with \(g_i=g_{i+1}=1\), eliminating the middle denominator gives
\[
 a_i d_i^2+a_{i+2}=a_{i+1}(d_i+d_{i+1}).
\]
Since both choices are odd, the jumps \(u=a_{i+1}-a_i\), \(v=a_{i+2}-a_{i+1}\) satisfy
\[
 u d_i^2\equiv v\pmod{2a_{i+1}}. \tag{A}
\]

**Theorem.** For each prime \(p>3\) there is a number \(H_p\le\exp(O(p\log^2p))\) with the following property. On any stretch starting at index \(s\) with \(p\mid b_s\), the numerator cannot reach \(a_s+H_p\) unless a step with \(g_i\ge p^2\) occurs before or on the first crossing. In fact a loss of the prime from the denominator must occur by that crossing. For \(p=5\) one can take \(H_5=66\).

**Proof.** Choose \(1\le k\le p-1\) with \(2+3k\equiv0\pmod p\). We construct an arithmetic progression of levels \(x\) imposing \(p\mid x\), \(x\equiv1\pmod3\), and the following extra restrictions. For \(0\le j<k\) let \(y_j=x-2-3j\). Require that for all odd
\[
 -1-3j\le u\le3,\qquad u d^2\equiv3\pmod{2y_j}
 \quad\Longrightarrow\quad u=3 . \tag{B}
\]
Below we bound the modulus of the progression.

Take the first such \(x\) with \(x\ge9k\) and \(x>a_s+2+3k\). Suppose \(p\mid b_i\) persists through the first landing at or above \(x\). Landing at \(x\) is forbidden by reduction. A jump of three from \(x-1\) to \(x+2\) shares a factor 3, impossible by adjacent coprimality. The crossing must be \(x-2\to x+1\). It has \(g=1\), as does any rise. Work backwards from this step. If \(y_j\to y_j+3\) has been forced, the predecessor \(z\) exists since \(a_s<y_j\). Also \(z<x\), so \(u=y_j-z\) lies in the interval of (B). The preceding step has \(g=1\), since \(3y_j\ge2x>2z\) and \(g y_j<2z\) with \(g\) positive odd. By (A) and (B) the predecessor is \(y_j-3\). After \(k\) such inferences \(y_k=x-2-3k\) occurs, contradicting \(p\mid y_k\) and reduction. The first loss of \(p\) costs \(g_i\ge p^2\) by Session 1 equation (1). The argument uses no bound on earlier drops away from these forced steps.

For \(p=5\), take \(k=1\) and \(x=60m+10\), where \(m=\lfloor(a_s+56)/60\rfloor\). Then \(a_s+5<x\le a_s+66\) and \(4\mid y_0\). In (A) an odd square is 1 modulo 8. This forces \(u=3\) in the interval \([-1,3]\).

The kernel-checked [r2_barrier.lean](proofs/r2_barrier.lean) proves (A) in divisibility form, the whole backwards implication under the finite local exclusions, the price for losing the prime, and the explicit result at 5. The file's `Guard.force` uses \(2y\mid z d^2+y+3\), equivalent for odd \(d\) to the congruence in (B) with \(u=y-z\). It allows even \(u\) in the test as well, which the congruence itself rules out. The construction for general \(p\) below is a mathematical proof.

### 2.1. An elementary explicit progression of modulus \(\exp(O(p^2))\)

Let \(P\) be the product of primes at most \(3p\) other than 3. For \(1\le t\le3p\) put \(m_t=8Pt-1\). Use the \(p\) values with \(t\equiv0\pmod3\) and the \(p\) with \(m_t\equiv1\pmod3\). These \(2p\) integers are pairwise coprime and coprime to \(3p\). A common prime of two would divide their index difference, hence would divide \(P\) or equal 3. Neither can occur.

Assign one member of each kind to each \(j\), and require both to divide \(y_j\). This is simultaneous CRT. For the first member \(m\), one has \(m\equiv-1\pmod 8\) and modulo every odd prime at most \(3p\). Thus \((r/m)=1\) in Jacobi notation for every positive \(r\le3p\). This follows by quadratic reciprocity for odd primes, and by the supplementary law for 2. Also \((-1/m)=-1\), ruling out every negative \(u\) in (B). For the second member \(m\), one has \(m\equiv7\pmod {12}\), hence \((3/m)=-1\), ruling out \(u=1\). The modulus bound follows from \(\log P=O(p)\) by the elementary Chebyshev estimate, obtained by bounding the product of primes in \((n,2n]\) by \(\binom{2n}{n}\) and summing over dyadic intervals.

### 2.2. A small-modulus sieve giving \(\exp(O(p\log^2p))\)

Here is a proof with explicit estimates to avoid any uniform prime-distribution hypothesis. For every bad \(u\) in (B), \(3u\) is a nonsquare. On odd integers the symbol \(\chi_u(m)=(3u/m)\), extended by zero to even integers, is a nonprincipal real Dirichlet character of period dividing \(8|3u|=O(p)\). To see nonprincipality by reciprocity, an odd prime to odd exponent can be tested independently with the other odd primes and the class modulo 8 held fixed. When there is none, the remaining nontrivial square class is among \(-1,2,-2\), detected modulo 8. Over a complete period the sum is zero by multiplying the units by one unit of value \(-1\). For any \(d\ge1\), complete multiplicativity and the period give
\[
 \left|\sum_{m\le X,\ d\mid m}\chi_u(m)\right|=O(p).
\]

We will choose \(O(\log p)\) fresh odd integers \(m\le X=p^{900}\) for each \(j\), imposing \(m\mid y_j\). Let \(S\) be the primes to avoid, including 2, 3, \(p\), and all prime factors used before. Throughout the construction \(|S|\le p^2\) for sufficiently large \(p\), since \(O(p\log p)\) choices of size at most \(X\) have \(O(p\log^2p)\) prime factors in total. We claim that among the integers up to \(X\) avoiding \(S\), the mean of each \(\chi_u\) has absolute value below \(1/10\).

Set \(z=p^4\). Partition primes in \(S\) at most \(z\) into blocks \(I_j\) in \((z^{2^{-j-1}},z^{2^{-j}}]\), \(j=0,1,\ldots\). In this paragraph \(j\) indexes sieve blocks only. There are \(O(\log\log p)\) nonempty blocks, each with reciprocal sum at most 4. Indeed for \(Y\ge2\),
\(\sum_{q\le Y}\lfloor Y/q\rfloor\log q\le\log(\lfloor Y\rfloor!)\le Y\log Y\)
over primes, and \(\lfloor Y/q\rfloor\ge Y/(2q)\). Use \(\log q>\tfrac12\log Y\) on a block.

For each \(I_j\), let \(U_j\) be the inclusion-exclusion sum for avoiding its primes, truncated at the even depth \(r_j=100+2j\), and \(E_j\) the unsigned next term. These are sums over squarefree divisors of the argument. If \(V_j\) is the exact avoidance indicator, the alternating binomial identity gives \(0\le V_j\le U_j\) and \(U_j-V_j\le E_j\). Hence
\[
 0\le U-\prod_j V_j\le E,\qquad
 U=\prod_j U_j,\qquad E=\sum_j E_j\prod_{h\ne j}U_h.
\]
In the divisor expansions of \(U,E\) all coefficients have magnitude at most one since the blocks are disjoint and the distinguished block in \(E\) exceeds its truncation depth. Every divisor is at most
\(z^{\sum_{j\ge0}(101+2j)2^{-j}}=z^{206}\).

Write \(M\) for the sum of coefficients divided by their divisors in \(U\). This factors over blocks. Each factor is at least \(\prod_{q\in I_j}(1-1/q)\ge e^{-8}\), by the same alternating truncation applied to independent events of probabilities \(1/q\). Thus \(M\gg(\log p)^{-O(1)}\). The corresponding sum in \(E\) is at most
\[
 M\sum_{j\ge0} e^8\,4^{101+2j}/(101+2j)!<10^{-3}M.
\]
Replacing each divisibility indicator by its average up to \(X\) costs \(O(z^{206}/X)\) in each expansion. With the character inserted, the normalized sum against \(U\) is \(O(p z^{206}/X)\) by the period bound. The absolute error from replacing the exact small-prime indicator by \(U\) is bounded by the average of \(E\). The remaining primes in \(S\) cost at most \(p^2/z\) in normalized sums. These errors establish the claim, since \(p z^{206}/X=p^{-75}\).

For an allowed \(m\), the congruence \(u d^2\equiv3\pmod m\) would force \(\chi_u(m)=1\), since \(3\) is a unit modulo \(m\). The claim implies that a proportion at most \(0.55\) of allowed integers can have value \(+1\) for each bad \(u\). Averaging over the still possible bad jumps, choose one modulus leaving at most this fraction. Append its prime factors to \(S\) and repeat. After \(O(\log p)\) choices none remain at that middle term. All imposed conditions are pairwise coprime across all levels, so CRT gives the desired progression. Its log modulus is \(O(p\log^2 p)\), and waiting for the initial lower bounds on \(x\) adds at most \(O(p)\) to the required increment over \(a_s\). The finitely many small primes can use §2.1. This completes the theorem.

A direct consequence is a restriction even with no cancellation bound. If \(p>3\) divides a denominator at the start of a segment with net rise at least \(H_p\), and all numerators of that segment lie in \([\eta H,H]\) with \(\eta\ge 2/p^2\), the segment is impossible. Indeed \(g_i<2/\eta\le p^2\) on its internal steps. The obstruction applies uniformly for \(5\le p\le c\log H/(\log\log H)^2\) and any fixed positive fractional net rise, taking \(c\) sufficiently small and keeping \(\eta\ge2/p^2\). This is local information on high excursions. A prime may still disappear during a deeper drop.

## 3. Independent audit and the new ceiling

**Theorem.** For every nonterminating path whose reduced numerators are eventually at most 36, the cancellations eventually equal 1 and the numerators eventually repeat one of
\[
\begin{array}{c|rrrrrrrr}
 A&8&11&16&13&16&11&8&13\\
 C&19&20&29&20&19&34&25&34\\
 D&16&19&32&29&26&23&34&29 .
\end{array}
\]
In particular all ceilings from 16 through 33 give exactly the integer intersection in Session 1 equation (16). With ceiling 34 through 36, the equivalent condition is a diagonal integer in the infinite legal set of at least one of these three degree-256 returns. Choose the initial denominator greater than twice the initial numerator, as in Session 1.

**Certificate and argument.** Run `PYTHONDONTWRITEBYTECODE=1 python3 experiments/r2_critic_graph.py`. The graph uses [symbol_graph.py](experiments/symbol_graph.py) for the candidate edge set and local images. On reviewing that implementation, \(D=\gcd(m,2a)\) imposes precisely the odd-choice condition at the tested prime and \(h=\gcd(m,ag)\) is checked to contain its full denominator power. Every actual source has a lift among the loop over \(x\pmod{mh}\), so its image survives the local division, with the target unit test coming from reduction and oddness. The two endpoint unit checks are sufficient for the necessary-condition argument. Products of residue sets can create additional paths. Initializing all residues at every old vertex at each pass avoids constraining an unknown history. In the original round, the successive sink and source cuts are justified since a deleted sink has no next edge and a deleted source no preceding edge. The finite-window constants of that calculation are separate from the eventual conclusion here.

The new [graph certificate](experiments/r2_critic_graph.py) discards edges between distinct strongly connected components after every pass. It computes those components by two traversals, then **checks a nondecreasing finite rank along every edge**, strictly increasing on every discarded edge. Thus the only property required of the component algorithm is independently checked. Any infinite path eventually stops increasing that rank. Each pass preserves a tail of every infinite path, with no bound on the transient length claimed.

| Added moduli | Reachable vertices / edges | Recurrent vertices / edges |
|---|---:|---:|
| \(64,27,25,7,11,13,17,19,23,29,31\) | 2706363 / 3333505 | 71569 / 73292 |
| \(49,169,243,625\) | 697843 / 713630 | 117838 / 120007 |
| \(1024,289,961\) | 1052190 / 1054924 | 64312 / 64312 |
| \(2401,729,2197\) | 551871 / 545260 | 11424 / 11424 |

Every surviving vertex has exactly one predecessor and successor. Reducing each cycle to its primitive word up to rotation gives 1150 cycles of type \(A\), 72 of type \(C\), 18 of type \(D\) and 56 of type
\[
 W=(8,11,16,13,22,23,16,17,32,13)
\]
with \(g=3\) on \(32\to13\) only. The graph cycles can have periods longer than their label words. Starting at the \(13\to22\) edge, repeat the local image calculation for \(W\) on all residues modulo \(2^{14}\). The ten successive residue counts are
\[
 684,1368,556,704,352,1024,512,2048,1024,0.
\]
This rules out \(W\). The stronger precision matters near the critical point \(-11\) of the first map of this rotation. These counts and the symbolic classification are exhaustive Python certificates, with no kernel verification claimed.

### 3.1. The two new profinite words are genuine

Here and below, phases start at 0. For odd \(p\) dividing a word, split into segments starting just after a division by \(p\), ending with the next such division. Use the residue \(x\) of the starting denominator and propagate up to the last step. If that step is \(a\to c\), require the residue before it to equal \(-c\) modulo \(p\). A regular root has every derivative factor \(2b_i+a_{i+1}\ne0\pmod p\) throughout the segment. Starting on its residue ball, each unit-denominator quadratic is an isometry onto the corresponding residue ball, by its secant and digit lifting. Restrict the last input to \(-c+p^e\mathbb Z_p\) where \(e=v_p(a)\), so even the division by 25 is handled. The last map is a bijection from this ball onto \(\mathbb Z_p\) expanding by \(p^e\), since its numerator has unit derivative. This gives a regular inverse branch for any next legal input. Intersecting the nested inverse images on repeated segments gives simultaneous legal orbits. All intermediate denominators before the last division are units at \(p\) on such a branch, since a zero residue would propagate to the forbidden zero at that division.

The script enumerates these residues and checks all lifts modulo \(p^2\) of critical candidates in \(D\). The last column shows their image at the next segment start.

| Word | \(p\) | Segment starts | Regular roots in the same order | Critical transitions |
|---|---:|---|---|---|
| \(C\) | 5 | 2, 4, 7 | \(\{2,3\},\{2,4\},\{2,4\}\) | none |
| \(C\) | 17 | 0, 6 | \(\{1,5,9,13\},\{1,16\}\) | none |
| \(C\) | 19 | 1, 5 | \(\{1,8,13,15\},\{3,4,9,10,14,18\}\) | none |
| \(C\) | 29 | 3 | \(\{14,25\}\) | none |
| \(D\) | 13 | 5 | \(\{6,12\}\) | \(9\mapsto7\), excluded |
| \(D\) | 17 | 7 | \(\{3,15\}\) | \(9\mapsto9\), invariant |
| \(D\) | 19 | 2 | \(\{3,6,11,12,13,15,16,17\}\) | none |
| \(D\) | 23 | 6 | none | \(\{1,2,15,16,19,21\}\mapsto19\), invariant |
| \(D\) | 29 | 0, 4 | \(\{14,25\},\{9,26\}\) | phase 0 residue \(5\mapsto14\), excluded |

The two invariant critical balls give forward orbits because every lift passes the first division and the image again has a legal residue. The lookup modulo \(p^2\) suffices there since there is exactly one division by \(p\) to exponent one in the segment. Starting the infinite local orbit at any other phase is possible by taking a suffix. At primes not dividing a numerator in the word there is no restriction except parity at 2.

At 2, every odd phase-zero input for \(C\) works. For each odd-even pair of numerators \(a,b\), reduce the intermediate \(x(x+b)/a\) modulo \(2^{1+v_2(b)}\) at odd \(x\). The four possibilities by phase are \(7\bmod8,1\bmod8,1\bmod4,3\bmod4\), respectively. Adding the following odd numerator gives valuation exactly \(v_2(b)\), so the output is odd and the argument repeats. For \(D\) the ball \(637\bmod4096\) maps bijectively onto \(125\bmod512\), which contains the starting ball. At each step, a ball with center \(x\) and precision \(t>\max(v_2(2x+c),v_2(a))\) maps to the ball of precision \(t+v_2(2x+c)-v_2(a)\) around the image, by the secant identity or one-digit lifting after scaling. The checked precisions are \(12,8,9,4,7,6,9,8,9\). Iterating this inverse branch gives a legal 2-adic orbit. Independent choices at the primes combine to give a legal profinite point for each word.

### 3.2. A common one-prime test at the new ceiling

For \(C\) at phase 3 and \(D\) at phase 0, the infinite admissible set at 29 projects onto exactly \(2^n\) classes modulo \(29^n\), for each \(n\ge0\). Each segment consumes one digit and has two disjoint full inverse branches. At \(D\) this uses elimination of the critical root by looking one segment ahead. Consequently each of these two phase-aligned words has at most \(O(X^{\log 2/\log 29})\) survivors among ordinary positive denominators at most \(X\), taking \(n=\lceil\log_{29}X\rceil\). An increasing integer orbit cannot have eventually periodic residues at 29. Otherwise a shift by a positive multiple of its period and of 8 would give two distinct late denominators with identical infinite branch sequences, hence a difference divisible by every power of 29. This count is for the selected phases. It makes no assertion about pulling the exponent through arbitrary transient maps.

There is a different behavior at 23 on \(D\). At phase 6 all late residues are 19 modulo 23. Within this ball the complete return is nonexpanding in the 23-adic metric by the critical secant factor and the single division by 23. It therefore induces a finite deterministic map modulo every \(23^n\) there. The seven intervening steps have 23-unit leading denominators. The full denominator sequence is eventually periodic modulo every power of 23. This demonstrates the need for an exact critical test before inferring aperiodicity at primes of the return denominator.

## 4. Scope of the literature check

I searched the title and abstract catalogue [openai/math CONTENTS.md](https://raw.githubusercontent.com/openai/math/main/CONTENTS.md) with 752 manuscripts in 380 families, SHA-256 `5199e83374beb115be652c482c23fd79f71c8666c3559a127fca580e577703c9`, for Mahler, integral orbits and points, polynomial iteration, dynamics, Egyptian fractions, greedy, and related variants. I found no family advertising a general theorem on integral orbits of rational polynomials or Mahler’s fractional-part problem. [Family 087](https://github.com/openai/math/blob/main/lean/docs/087.md) concerns volume products of convex bodies. [Family 025](https://github.com/openai/math/blob/main/lean/docs/025.md) concerns short Egyptian decompositions without prescribed odd greedy choices.

I also searched the full extracted text of the three supplied PDFs. In [sim-adelic.pdf](atg-ref/sim-adelic.pdf), pp. 96–100 and 150–158, orbit terminology concerns frequency dilation. In [spec-height.pdf](atg-ref/spec-height.pdf), pp. 7, 72–73 and 201–204, it concerns frequency and embedding actions. In [atg.pdf](atg-ref/atg.pdf), p. 96, the group orbit refers to a code tensor. These checks give no indication of an existing polynomial integrality theorem among the requested materials. The search covers catalogue entries and the three PDFs. Other full manuscripts may contain relevant lemmas.

## 5. Formal scope

The two Lean files import the indicated upstream module directly. They have both passed `flock /tmp/math-sprint-lean-build.lock lake env lean` from the supplied checkout, with the printed axiom sets limited to `propext`, `Classical.choice`, and `Quot.sound`. The proofs concern the exact rational return map and reduced step equations. No upstream termination proof, formal graph certification, or fully formalized asymptotic theorem is claimed.

## 6. Elementary dominant primes with a sparse exceptional set

This variant of the spacing theorem uses prime powers throughout the limiting argument. It does not require any radical estimate or arithmetic geometry input.

**Theorem.** Suppose the reduced trajectory has unbounded numerators, eventual rises at most three and, at all high numerator values,
\[
 g_i\le C a_i^\alpha,\qquad 0<\alpha<\frac{16}{9+\sqrt{129}}.
\]
For every fixed \(\epsilon>0\), all except \(O_\epsilon(1+\log\log N)\) indices \(i\le N\), \(N\ge3\), have a prime of exponent one in \(d_i\) satisfying
\[
 \log P_i\ge(1-\epsilon)\log d_i .
\]
Implicit constants may depend on the trajectory and the displayed parameters. More precisely, set
\[
 \mathcal E=\{i\ge1:3^{v_3(d_i)}>i^4\}.
\]
Along any sequence \(n\to\infty\) with \(\operatorname{dist}(n,\mathcal E)\to\infty\), the largest prime factor of \(d_n\) has exponent one eventually and log ratio tending to one. Distance to the empty set is infinite.

### 6.1. Collecting the powers

We may discard the finite initial segment before the rise bound holds, retaining the original time indices. Thus \(a_i,g_i=O(i+1)\). Write \(D_i=\log d_i\). The estimates \(D_i=\Theta(2^i)\), \(D_{i+1}=2D_i+O(i+1)\) imply \(D_i/2^i\to\kappa>0\) by absolute summability of the differences.

We record precisely the occurrence rule. A power \(q^h\parallel d_i\) larger than every cancellation through a given later horizon forces \(v_q(b_i)<h\). Indeed if both exponents were at least \(h\), the excess \(a_i d_i-b_i\) and the unreduced denominator \(b_i d_i\) would both be divisible by \(q^h\), hence so would \(g_i\). When \(v_q(b_i)<h\) the excess has valuation exactly \(v_q(b_i)\), and the next denominator exponent is \(h\). It cannot decrease through the horizon by the retention law. A later choice with exponent at least \(h\) would again force \(q^h\mid g\), and choices with lower exponent leave the denominator exponent unchanged. In particular the recorded exponent remains exact. This argument works for small prime bases.

If \(i<j\) both belong to \(\mathcal E\), then \(j\gg i^4\) for large \(i\). Otherwise the two powers would both exceed every intervening cancellation, contradicting the occurrence rule applied to the smaller of the two powers. Explicitly, if \(g_t\le K(t+1)\), a repeat requires \(K(j+1)>i^4\). Thus successive large elements at least square, giving \(\#(\mathcal E\cap[1,N])=O(1+\log\log N)\).

Fix a sequence \(n\to\infty\) as in the theorem. Choose integer radii \(R_n\to\infty\) with \(R_n\le\sqrt n\) so that \([n-R_n,n+R_n]\) avoids \(\mathcal E\). In each such window record **every exact prime power** \(q^h\parallel d_i\) larger than \(Y=(2n)^4\). All bases exceed 3, by oddness and the definition of \(\mathcal E\). All recorded bases are distinct and the powers occur unchanged in \(b_{n+R_n+1}\), by the occurrence rule. The omitted powers in any one choice have total log mass at most \(Y\log Y=o(2^n)\), by counting their possible bases. There is no assumption that the base of a recorded power exceeds the numerator.

### 6.2. Comparison with two weights

For each entry define
\[
 \ell=\log q,\qquad M=h\ell,\qquad L=(M+\ell)/2,\qquad \delta=L-\ell=M-L.
\]
Order entries by \(L\) in a window. Fix
\[
 \frac{1+\sqrt{129}}8=\beta_0<\beta<\min(2,2/\alpha-1).
\]
For any two ordered entries \(r,s\), we have, uniformly for large \(n\),
\[
 (\beta+1)L_r\le\ell_r+\ell_s . \tag{C}
\]
Indeed at the common horizon the numerator \(a_*\) is \(O(n)\). Use the shifted two-prime obstruction by choosing \(z>a_*\) with \(q_r\mid z, q_s\mid z+1,z\equiv1\pmod3\) and \(z\le a_*+3q_rq_s\). While the primes remain, a first crossing of \(z\) could only land at \(z+2\), by a rise of three from \(z-1\), whose endpoints would share 3. Unboundedness forces a first decrease of one of the recorded exponents at a step with input numerator below \(z\). Its cancellation is at least \(\exp(2L_r)>Y\). Since \(a>g\), for large \(n\) the \(O(n)\) term is absorbed by \(3q_rq_s\) and the assumed bound on \(g\) applies. Thus
\[
 (2/\alpha)L_r\le\ell_r+\ell_s+\log6+(\log C)/\alpha .
\]
Here \(L_r>\frac12\log Y\), so the strict margin in the choice of \(\beta\) yields (C).

Two useful forms of (C) are
\[
 M_s\ge\ell_s\ge M_r+(\beta-1)L_r\ge\tfrac{\beta+1}2 M_r,
 \qquad
 L_s-L_r\ge(\beta-1)M_r+(2-\beta)\delta_r+\delta_s . \tag{D}
\]
In particular the two orders by \(M\) and by \(L\) agree. Telescoping the second inequality through any finite ordered sublist ending at \(s\), and retaining the final \(\delta_s\), gives
\[
 (\beta-1)\sum_{r\text{ earlier}} M_r\le\ell_s . \tag{E}
\]
Keeping this last term prevents a repeated power from hiding in the maximum.

### 6.3. Every nonzero limiting entry is simple

Normalize \(M,\ell,L,\delta\) by \(\kappa 2^n\). At each relative time \(i\in\mathbb Z\), sort the entries from time \(n+i\) in decreasing mass order, padding by zeros. Pass to a diagonal subsequence with convergence of every coordinate, using boundedness at each fixed relative time. The uniform geometric separation in (D) gives a vanishing geometric bound on mass beyond the first \(r\) entries as \(r\to\infty\). Thus the limiting lists have total mass exactly \(2^i\) at time \(i\). Discard the zero entries. The inequalities (C)–(E) hold for all finite ordered sublists of the remaining array because distinct positive occurrences are strictly separated by (D), so any such finite order holds eventually in the approximants. For each entry either \(\ell=M\) or \(\ell\le M/2\), by integrality of the exponent in every approximant.

Let \(w_i\) be the maximum mass among all times through \(i\). It exists since those times have finite positive total mass \(2^{i+1}\). From (E), by taking a supremum over finite subsets of the earlier entries in mass order,
\[
 2^{i+1}\le w_i+\ell(w_i)/(\beta-1).
\]
Consequently \(w_i\ge m2^i\), \(m=2(1-1/\beta)>1/2\), so \(w_i\) belongs to time \(i\) and these maxima are strictly increasing. If \(\ell(w_i)\le w_i/2\), the right side would be strictly less than \(2w_i\le2^{i+1}\), since \(\beta>3/2\). Hence every maximum has \(\ell=M\).

Any other positive entry \(r\) lies strictly between consecutive maxima \(w_i,w_{i+1}\) since they tend to zero to the left and to infinity to the right. By (C), \(\ell_r\ge\beta w_i\). If \(\ell_r\le M_r/2\), then \(L_r\ge3\ell_r/2\) and
\[
 w_{i+1}\ge(\beta+1)L_r-\ell_r\ge\frac{3\beta+1}{2}\ell_r
 \ge\frac{\beta(3\beta+1)}2 w_i .
\]
This contradicts \(w_{i+1}/w_i\le2/m=\beta/(\beta-1)\) for \(\beta>3/2\). Every positive entry therefore has \(\ell=M=L\).

Now (C) is precisely ratio separation by \(\beta\) on the masses. [Lemma 5 in the adelic supplement](R2_ADELIC.md#6-a-sharp-spacing-bound-for-the-radical-argument), an elementary result on lists of real numbers, gives a singleton \(2^i\) at each relative time. In particular the leading central pair \((M,\ell)\) converges to \((1,1)\), forcing exponent one in the approximants and a prime with the claimed log ratio. If the conclusion failed for some chosen sequence, applying this argument to a subsequence of failures would contradict that convergence. This proves the precise assertion. For fixed \(\epsilon\), all sufficiently late failures must lie within a fixed distance of \(\mathcal E\), or there would be a sequence of failures with distance tending to infinity. The size estimate for \(\mathcal E\) proves the stated count.

The proof leaves open individual windows at exceptionally large powers of 3. The two-prime obstruction used in (C) needs both bases prime to 3. This is where an independent radical estimate can upgrade the conclusion to every late index.

### 6.4. Sharpening the exceptional count to an iterated logarithm

In fact for every fixed \(\epsilon>0\) the number of failures through \(N\) is
\[
 O_\epsilon(1+\log^* N),
\]
where \(\log^* N\) is the number of iterations of the natural logarithm needed to reach a value at most 1. To see this, omit the entire power of 3 at each step, and otherwise carry out the same construction with \(R_n=\lfloor\sqrt n\rfloor\). The proof needs the correct limiting total only at each **fixed** offset. Therefore the conclusion still holds on any sequence of central times along which
\[
 \frac{v_3(d_{n+j})\log 3}{2^{n+j}}\longrightarrow0
 \quad\text{for every fixed }j\in\mathbb Z .
\]
All other omitted mass remains at most \(Y\log Y\) per choice, and every retained base exceeds 3.

Fix \(\epsilon>0\). There exist \(K<\infty\) and \(\tau>0\) such that every sufficiently late failure lies within distance \(K\) of
\[
 \mathcal E_\tau=\{i:v_3(d_i)\log3\ge\tau 2^i\}.
\]
Otherwise choose successively later failures with \(K=t,\ \tau=1/t\) for integers \(t\to\infty\) and no such neighbor. These central times satisfy the preceding limit at every fixed offset, a contradiction. By the occurrence rule, consecutive \(i<j\) in \(\mathcal E_\tau\) require \(K_0(j+1)\ge\exp(\tau2^i)\), where \(g_t\le K_0(t+1)\). In particular \(j\ge\exp(i)\) for all large \(i\). Iterating the logarithm gives the stated count, including the fixed neighborhoods of the exceptional indices. The constants obtained by compactness are ineffective.
