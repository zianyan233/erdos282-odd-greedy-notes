# Erdős 282 · Lab D

**Both questions remain unresolved here.** Two approaches survived testing. One compares the same square expansion at adjacent times. The other keeps track of which terms cancel each prime at a proposed stop. The odd problem gave a different result. One can prescribe a terminating continuation on a nearby input while keeping much more of the original orbit than the first few choices.

[Status and replay instructions](STATUS.md) · [Complete verification log](verify.log)

## The rule under test

The [pinned Lean problem](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/282.lean) deletes each denominator it uses. Write \(R_j\) for the remainder after **exactly** \(j\) subtractions, starting with \(R_0=x\). The upstream function at index \(i\) returns \(R_{i+1}\). At a positive remainder the next denominator is the least remaining \(d\ge 1/R_j\). In the square case the word lists the **roots** \(c\), so the term is \(1/c^2\). An ordinary square choice with positive remainder afterwards satisfies

\[
   \frac1{c^2}<R_j<\frac1{(c-1)^2},\qquad c\ge2.
\]

The right inequality needs proof if the predecessor was used. Both surviving methods handle that issue explicitly. The odd target restricts \(x\) to \((0,1)\) with odd reduced denominator. The square target restricts rational \(x\) to \([0,\pi^2/6-1)\cup[1,\pi^2/6)\).

## Phase 1 · Five tests

| Prototype | Proposed test | Outcome |
|---|---|---|
| Finite projections at several primes | Exclude all terminal continuations of the observed residues and square classes | Rejected for these observations. A constructive Lean theorem realizes exact tail lengths on a smaller input. |
| Prime valuations across cuts | Predict cancellation from the positions where valuations peak | Maxima alone failed. Keeping the denominator of a hypothetical completion at two adjacent cuts led to a quantitative stopping criterion. |
| Transfer operator on path histories | Detect infinite orbits by vectors that change little under the shift | Rejected. Long terminating paths already give small errors. |
| Boundary of the graph of prime incidences | Test compatibility of local quadratic characters on an entire terminal word | Retained. The interaction signs cancel in pairs. The resulting congruence is sharp, and retaining integer sizes leads to a three-step classification. |
| Primitive lattice points of successive remainders | Force the ratios of square deficits to leave a small set of rational directions | Local restrictions proved. Rejected as a general argument because the requisite cells can disappear immediately. |

These are designs and tests for this problem. The terminology describes the objects actually used. No priority claim is made. In particular there is no asserted analytic extension of the real ceiling to a non-Archimedean field.

### 1. Finite projections and prescribed continuations

Track the digits, every reduced numerator and denominator modulo \(m\), and the denominator modulo multiplication by a rational square. The objective was to find an observed state that no terminating input could share. The supplied [square approximation result](sq-repo/lean/LocalObstructions.lean) already rules out the proposed obstruction for its square window. The experiment prompted the following common construction.

**Lean result.** Let the remainder at a positive cut be \(R_N(x)=a/b\) in lowest terms. Fix any \(m>0\). In the odd problem choose **any positive odd** \(s\). There is a rational \(0<y<x\) with odd denominator and the same first \(N\) choices such that

* \(y\) terminates in exactly \(N+as\) steps. Every extra denominator is \(bs\,h^2\) with \(h\) odd.
* \(x-y<2/(N+2)\). At each cut from 0 through \(N\) the remainders differ by \(x-y\), and their reduced numerators and denominators agree modulo \(m\).
* For a single positive odd \(u\equiv1\pmod m\), every one of those reduced denominators for \(y\) equals its counterpart for \(x\) times \(u^2\).

For the square recursion choose any positive integer \(s\). The construction has the same prefix and congruence conclusions with \(a\,b\,s^2\) extra terms of the form \(1/(bs h)^2\). The stated distance estimate is for the odd case. The square statement concerns the recursion on smaller inputs, which preserves membership in the lower window for a positive input there.

The mechanism is to express \(R_N=t/B\), then realize a tiny greedy sum \(z\) of exactly \(t\) terms with \(u^2(t/B-z)=mJ\) and \(\gcd(J,u)=1\). Increasing the modulus by factors of the prefix denominators before the construction prevents unwanted reduction. See [the induction](experiments/adelic.md) and [Shadows.lean](proofs/Shadows.lean), especially `OMA.Shadows.prescribed`, `odd_shadow` and `squares`.

[Exact tests](experiments/adelic.txt) at \(m=1{,}441{,}440\) include \(5/17\) with prefix \(5,11\) and residual \(3/935\). Two smaller inputs have 3 and 9 more terms. The square test at \(1/2\) with prefix \(2\) has 4 more terms. [The script](experiments/adelic.py) also tests a separate construction at roots \(2,3,4\).

The quantifier matters. Each continuation changes \(x\). This blocks a certificate using only those finite observations. The exact height of the original rational is lost, which motivates the fixed-denominator argument below.

### 2. Valuations and the information lost at a cut

For the odd rule, store the componentwise maximum of the prime valuations of the original denominator and all chosen labels. [The replay](experiments/recycling.py) tested reduced inputs in \((0,1)\) with odd denominators from 3 through 179 for up to ten steps. Of 34,956 steps leaving a positive remainder, 4,044 gave a reduced denominator strictly below this LCM. Multiplying the previous denominator by the new label overestimated it 13,379 times.

For squares test the word \((a,b,ab)\) with coprime \(2\le a<90\) and \(a<b<180\). Each prime dividing \(ab\) has exactly two peak positions. Among words reproduced by the greedy algorithm, only 3 had reduced input denominator dividing \(ab\), and 1,994 missed. The word \((2,3,6)\) gives \(7/18\). The support pattern alone does not measure how much cancellation occurs.

A second experiment split a terminal word into a nonempty subset and its complement, with root LCMs \(U,V\). It tested whether
\(\gcd(U^2,\operatorname{lcm}(q,V^2))\) times the subset sum is a positive integer. All 1,009 tests passed on a family of successively longer words. This test needs the proposed **future**. The surviving idea replaces the future by one hypothetical reciprocal square at the current LCM, then compares two consecutive values. [Transcript](experiments/recycling.txt)

### 3. Transfer on histories

Give each path history its own basis vector, shift it to the next history, and send a stopped path to zero. The desired diagnostic was a small relative error for an approximate fixed vector of this operator. On the finite block \(Te_j=e_{j+1},\ Te_{d-1}=0\), the constant vector differs from its shift in just one coordinate. In [the computation](experiments/operators.py) the squared relative errors at depths \(2,4,8,16\) were \(1/2,1/4,1/8,1/16\) in both variants. All eight trajectories terminated. They used successive squarings of denominator 5 or 9.

This tests a diagnostic, without making an infinite-dimensional spectral claim. The vectors can live on different inputs as the error shrinks. The exact long family in Phase 2 reinforces this objection even when a stringent arithmetic condition is imposed.

### 4. A boundary on prime incidences

The ordinary prefixes of a fixed input only give a chain. A terminal word supplies a more useful graph. Take the positions as vertices, with one edge per selected prime supported on exactly two positions after clearing denominators. Form a second graph on these primes by joining edges meeting at one position. The boundary of a sign assignment on the second graph records the errors in a naive test of the individual characters.

In the [84 greedy examples](experiments/operators.txt) with two prime labels, removing the other prime factors changed **both** local signs in 48 cases. The product survived. Another [scan](experiments/adelic.txt) examined 20,500 candidates and retained 176 satisfying cancellation and the greedy inequalities. In 71 of those examples the correction modulo 32 was 16. This ruled out dropping the correction. Phase 2 gives the exact formula.

### 5. Primitive lattices of square deficits

Write \(n^2-1/R=v^2>0\) with integral \(v\) and assume the ordinary strict cell \((n-1)^2<n^2-v^2\). A transition \((n,v)\to(m,w)\) subtracts \(1/n^2\) and leaves \(1/(m^2-w^2)\) in another such cell. Retain the primitive directions of \((v,n)\) and \((w,m)\), with first coordinates \(d=v/\gcd(v,n)\) and \(e=w/\gcd(w,m)\).

**Lean results.** For odd \(v>1\), both ratios \(n/v,m/w\) cannot be integers. If \(v,w\) are squarefree, no positive unit remainder is possible after the second subtraction. Starting with these cells, the upstream remainder at index 2 is nonzero. With a preceding cell \((h,u)\) where \(u,v\) are odd and greater than one, the restriction is \(64v<81d^6e^2\). A key elimination gives \(\gcd(w,m)\mid 2A(A-d)(A+2d)\) for \(A=d(v-n/v)\) in the three-cell setting.

See [the derivation](experiments/lattice.md) and [Lattice.lean](proofs/Lattice.lean), `OMA.SquareLattice.cubic_divisor`, `three_cells`, `two_cells`, `no_squarefree_pair` and `upstream`. The [search](experiments/lattice.py) found 143 square-deficit successors among 461,370 initial cells and 14 cases permitting another unit. At \(1/2\) the first two deficits were nonsquare integers, followed by ten nonintegral deficits. No mechanism has been proved that forces later cells of the required kind. [Transcript](experiments/lattice.txt)

## Phase 2 · Comparing completions at adjacent cuts

All declarations in this section are in [Recycling.lean](proofs/Recycling.lean), namespace `OMA.Recycling`.

### A denominator that belongs to the prefix

After \(j\) subtractions leaving a positive remainder let \(S\) be the sum already subtracted and \(B\) the LCM of the **roots**, initially \(S=0,B=1\). Define

\[
  F(S,B)=S+\frac{1}{B^2},\qquad
  \delta(S,B)=\operatorname{den}\bigl(BF(S,B)\bigr).
\]

The defect \(\delta\) is a positive integer. The putative last root \(B\) may already have been used. The definition makes no claim about its eligibility. It measures the cost of getting an integral numerator at this particular completion.

Let the next actual root be \(c\), and put \(B'=\operatorname{lcm}(B,c)\), \(S'=S+1/c^2\). Choose any common positive multiple \(D\) of \(\delta(S,B),\delta(S',B')\). Write \(g=\gcd(B,c), B=gu, c=gv\). The case \(v\ge2\) adds a factor to the LCM. The two scaled completions \(a=DBF(S,B)\) and \(z=DB'F(S',B')\) are integers. Eliminating \(S\) gives

\[
       D(u^2+1)+aguv^2=Dv^2+zguv .
\]

The information common to both cuts is now visible even when \(g\) is huge. Reducing in the two directions gives
\[
       v\mid D(u^2+1),\qquad uw=D(v^2-1),\quad w\ge1.
\]
Multiply the first divisibility by \(w^2\) and use \(uw\equiv-D\pmod v\). This yields \(v\mid D(w^2+D^2)\), so \(v\le2D^3w^2\). Combining with \(uw<Dv^2\) proves
\[
                    u^2\le2D^5v^3 .
\]
See `divisibilities` and `cost`. This reverse divisibility is the extra constraint that maxima alone missed.

### The fixed rational input enters the proof

Write \(q=\operatorname{den}x\). At a strict ordinary choice, \(x\) cannot equal \(F(S,B)\) because \(1/B^2\) cannot lie strictly between the consecutive reciprocal squares. The distance between these two rationals is at least \(1/(qBD)\). If \(x<F(S,B)\), this distance is below \(1/B^2\). If \(x>F(S,B)\), it is below \(1/(c-1)^2\). Thus

\[
                    B<qD\quad\text{or}\quad(c-1)^2<qBD .
\]

In the first case \(c=gv\le gD(u^2+1)\le 2DB^2\). In the second, use \(c^2\le4qBD\) and \(B^2\le2D^5c^3\). Squaring the first inequality and substituting the second leaves one power of \(c\) on the left.

**Lean result** (`spacing`, `envelope`, `adjacent`). Whenever \(c\nmid B\), \(c\ge2\) and the two strict ordinary inequalities hold, we have

\[
                         \boxed{c\le32q^2D^7}.
\]

This argument only uses the current choice and the prefix. No eventual stop is assumed. It gives a lower bound on the amount of failed cancellation required to add a large root to the LCM.

### An explicit stopping bound with deletions

`Cut` stores time, \(S,B\), the last root, and the remaining set in the upstream recursion. Its starting state is always included. Each subsequent cut requires a strictly positive remainder after the subtraction. `Budget x M n` means \(\delta\le M\) at all these cuts through time \(n\).

**Lean result** (`deadline`). Take a prime \(p\equiv3\pmod4\) with \(p\ge16\) and \(p>M\). Set \(C=32q^2(M^2)^7\). If the budget holds through \(i+1\), and for a natural \(t\)
\[
           (p-1)!\max(p,C)^6 < 4\cdot 2^{2^t},
           \qquad p+2t\le i+1 ,
\]
then `greedyUnitFractionRem {n | IsSquare n} x i = 0`.

The following is the argument of `inert`, `Cut.wall` and `grow`.

1. Use the product of the two adjacent defects for \(D\), so \(D\le M^2\). A positive cut ending in root \(p\) would have \(p\nmid B\) before the step, since all earlier roots were smaller. The first divisibility would force \(p\mid D(B^2+1)\). Since \(-1\) is a nonsquare modulo \(p\), one defect would have to be at least \(p\). This exclusion needs no upper greedy inequality.
2. The first root \(c>p\) skips a label, so \(c-1\) is available. The remaining gap after subtracting is below \(4/c^3\). This forces the ordinary inequality at the next step even if the predecessor was deleted. For later consecutive choices \(k,c\), it gives \(k^3\le4c^2\).
3. Before crossing \(p\), \(B\mid(p-1)!\). Afterwards \(B\le(p-1)!k^6\) when the last root is \(k\), because \(k^6c\le16c^5\le c^6\). Each increase of the LCM beyond the crossing can occur only at \(c\le C\) by `adjacent`, including the crossing step if it increases the LCM. Hence \(B\le(p-1)!\max(p,C)^6\) throughout.
4. At time \(i+1\ge p+2t\), two-step growth forces the last root to be at least \(4\cdot2^{2^t}\). This contradicts its divisibility into \(B\) at a positive cut. `exists_cut` converts the contradiction to the stated upstream equality.

`bounded_iff` proves, for each rational \(x\), that eventual termination is equivalent to bounded defect over **all** positive cuts. `reduction` gives this equivalence for the exact type of the square question in both windows. The finite estimate is the quantitative content. A bound at each separately fixed finite horizon, proved by `finiteBudget`, cannot supply one bound for all horizons.

### The exact two-completion case

A separate descent strengthens the estimate when the two proposed final roots are \(B\) and \(Bc\). Suppose
\[
 B(S+1/B^2)=a,\qquad Bc(S+1/c^2+1/(Bc)^2)=z
\]
are nonnegative integers, \(B>0,c\ge2\). Then \(c^2=B^2+1\pm kBc\) for \(k=|ac-z|\). In the plus equation, replacing \(c\) by \(c-kB\) reverses the sign. In the minus equation the replacement is \(B-kc\) for \(B\). The smaller pair gives a descent to \(B=0,c=1\), preserving the two residue conditions. `descend` obtains \(k\mid B\) and \(c=1+kj\) for some \(j\ge0\). In particular \(\gcd(c,z)=1\).

* If \(x\) is the **second completed value**, `terminal` gives \(c\mid q\) and \((Bc)^2\le(q-1)(q+1)^2q^2\). The height estimate comes from \(Bd=c^2-1\) and \(c\mid d^2+1\), so \(B^2\le(c-1)(c+1)^2\) by `height`.
* Even when \(x\) differs from both values, if \(1/c^2\le x-S<1/(c-1)^2\), `horizon` gives \(c\le q^2+4\).

[The finite check](experiments/recycling.txt) tested 10,074 admissible arithmetic pairs through \(B=10{,}000\). It found 37 reverse pairs and 37 forward pairs outside \(c=B^2+1\). Equality in the height estimate occurs already at \((B,c)=(3,2),(12,5),(33,10)\). The recursion used to enumerate the pairs in Python is only a finite cross-check.

There is a serious limit on applying the descent backwards. In the recorded greedy example \((5,29,10513,1524385)\) the input is \(62788/1524385\). Replacing the last two roots by \(145\) gives a sum with denominator \(21025\), which fails to divide \(145\). The later completion alone does not justify assuming the earlier one.

### Arbitrarily long words at defect one

Start from \(B_0=1,S_0=0\) and define
\[
 c_j=B_j^2+1,\qquad B_{j+1}=B_jc_j,\qquad
 S_{j+1}=S_j+1/c_j^2,\qquad x_i=S_i+1/B_i^2 .
\]
The identity \(x_{i+1}=x_i-1/c_i\) is `shift`. The prefix inequalities in `prefix_cut` and `earlier` force the prescribed choices despite the changing input.

**Lean result** (`long_low_defect`). For every \(i\ge2\), \(x_i\) is in the lower square window with reduced denominator \(B_i\). Its greedy roots are \(c_0,\ldots,c_{i-1},B_i\). It takes exactly \(i+1\) subtractions, and the defect equals one at every positive cut. The first three inputs are \(3/10,\ 293/1010,\ 298888583/1030302010\).

Thus even \(M=1\) cannot give a uniform bound on length independent of \(x\). Conversely it would be wrong to set \(M=q\) for arbitrary inputs. In [the nine-step scan](experiments/defects.txt) of 1,522 reduced inputs in \((0,1/2]\) with \(q\le100\), there were 8,340 positive cuts with \(\delta>q\). For \(1/2\) the twentieth defect had 4,296 bits. [The experiment](experiments/defects.py) checks the arithmetic bounds directly, using \(\operatorname{lcm}(\delta,\delta')\) for \(D\). The observed growth at \(1/2\) is finite evidence only.

## Phase 2 · Prime incidences and integer triangles

### The character correction and its sharpness

Let \(a/q=\sum_{i\in V}1/n_i^2\), with \(q>0\), and let \(L>0\) be a common multiple of the roots. Put \(w_i=L/n_i\). Select primes \(p\equiv1\pmod4\) satisfying \(qp\mid L^2\) whose supports \(E_p=\{i:p\nmid w_i\}\) have size two. Remove from each \(w_i\) one copy of every selected prime dividing it, giving \(v_i\). Write \(G\) for the product of the selected primes, and define
\[
      J=\prod_p \left(\frac{\prod_{i\in E_p}v_i}{p}\right).
\]

**Lean results.** In [Operators.lean](proofs/Operators.lean), `OMA.PairFlux.terminal_boundary` identifies \(J\) with the Jacobi symbol \((2/G)\). For \(E_p=\{i,j\}\), the cancellation \(w_i^2+w_j^2=0\bmod p\) makes \(2w_iw_j\) a nonzero square. Stripping factors leaves interaction signs between prime labels. A pair of supports meeting once contributes the two symbols \((p/s)\) and \((s/p)\), equal by reciprocity. The product cancels all such pairs. This is the boundary calculation behind the second graph.

If each weight at an endpoint is odd, `dyadic_boundary` proves
\[
       \sum_i w_i^2 \equiv G^2\sum_i v_i^2-8(1-J)\pmod{32}.
\]
The mechanism at 2 is that the product of two quantities \(m^2-1\) for odd \(m\) vanishes modulo 32. The resulting additive identity counts each prime twice. See [the graph calculation](experiments/operators.md) and [the calculation at 2](experiments/adelic.md).

**Length test** (`terminal_squarefree`). If \(L\) is odd and squarefree, \(q\mid L\), every \(n_i\mid L\), and each prime of \(L\) divides exactly two roots, then
\[
                           \boxed{a\equiv q\,|V|\pmod{96}} .
\]
Here the local cancellation forces the primes to be \(1\bmod4\). Removing them all gives \(v_i=1\). Combining the result modulo 32 with reduction modulo 3 yields 96. This applies independently of the greedy order. **Squarefreeness of the input denominator alone does not give these hypotheses.**

The factor of two in the modulus cannot be increased uniformly. The genuine greedy word
\((89,8741,353094893,274689818914457)\)
has \(a=34682274500,\ q=L=274689818914457\). It meets the graph hypotheses and fails the congruence modulo 192. See `sharp_graph` and `sharp_greedy`.

### A complete three-step answer for squarefree denominators

**Lean result** ([Markov.lean](proofs/Markov.lean), `OMA.Markov.squarefree_by_three_iff`). For every reduced \(x=p/q\in(0,1)\) with squarefree \(q\),
\[
 R_3(x)=0 \quad\Longleftrightarrow\quad
 x\in\left\{\frac3{10},\frac3{65},\frac3{442}\right\}.
\]
The three words are \((2,5,10),(5,13,65),(13,34,442)\). All three require exactly three subtractions. `squarefree_second_pos` proves \(R_2(x)>0\) throughout the stated domain. This classification does **not** require the odd LCM or the two-position hypothesis of the length test.

To get the classification, retain the integer sizes of the labels on a triangle. For three roots \(1<m<n<r\) put \(N=mnr\). If \(q\mid N\), the rational \(u=nr/m\) solves
\[
              u^2-(xN)u+n^2+r^2=0 .
\]
This monic polynomial has integer coefficients, so \(u\) is integral, and so are its two analogues. For \(L=\operatorname{lcm}(m,n,r)\) the resulting divisibilities force \(L^2\mid N\). Putting \(g=N/L^2\) gives a factorization
\[
    (m,n,r)=(gab,gac,gbc),\qquad
    (a,b,c)=(L/r,L/n,L/m).
\]
For squarefree \(q\), clearing denominators gives \(q\mid N^2\), hence \(q\mid N\). The factorization then gives \(q\mid mn,mr,nr\). Under this pair condition, \(L\mid xN\), and
\[
                    a^2+b^2+c^2=kabc
\]
for a positive integer \(k\).

Vieta descent forces \(k\le3\). For \(k\ge4\), the polynomial \(X^2-kabX+a^2+b^2\) is negative at \(b\), so exchanging \(c\) for its other root strictly decreases the sum after sorting. There is a second restriction from greediness. After removing the scale \(g\), put \(d=kab-c\). The two strict upper bounds on the first and second choices give
\[
           a^3<2d<4k\le12,\qquad b\le kad\le30 .
\]
`ordinary_of_trace` supplies the upper bounds even in the case of adjacent roots. A finite Lean calculation now suffices, including the restoration of the scale. [The detailed proof](experiments/operators.md) gives the two inequalities and the full table.

Two wider classifications help isolate the arithmetic input. Assuming just \(q\mid mn,mr,nr\) adds \(3/9802\) and \(3/260\) to the three values. The alternative \(q^2\mid N\) adds only \(3/9802\). See `pair_trace_iff` and `trace_iff`. As an independent numerical check, [operators.py](experiments/operators.py) tested all 53,889 reduced inputs in \((0,1)\) of squarefree denominator up to 500 and recovered exactly the first three values.

## The unresolved step

* **Odd.** The terminating inputs can track a hypothetical infinite orbit at all the finite observations above while changing the reduced denominator by a large square. The construction provides no control of the trajectory with the denominator fixed. The [supplied odd results](odd-repo/STATUS.md) address other restrictions on numerator growth and periodic words.
* **Squares.** The graph constrains particular finite terminal patterns. An arbitrary later stop need not have a squarefree LCM, pair supports, or a squarefree denominator at the start of its last three steps. The boundedness reduction applies to every input. It requires one bound per input independent of time. Neither such a bound throughout the admissible window nor unboundedness for one fixed admissible rational has been proved.
* **Scope of verification.** All theorem statements above refer to Lean declarations. The enumerations and finite examples explicitly attributed to Python are reproducible computations. They carry no assertion about unseen lengths. The [supplied square work](sq-repo/STATUS.md) includes other results on local approximation, terminal LCMs and height. No conditional arithmetic conjecture is used here.
