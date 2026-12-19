# A power saving for the odd greedy residue trees

The theorems below are paper proofs. For balanced blocks without inserted isometries, [Intersection.lean](proofs/Intersection.lean) proves the finite implication from the reflected divided-difference data and binary separation to (6), with explicit bound \(4(m+1)2^{-m}\). Its \(\mathrm{collision13}\) theorem uses the actual ring \(\mathbb Z/13^m\mathbb Z\) for the slope comparison. The analytic verification of those hypotheses for the inverse maps is on paper. [IntersectionMoment.lean](proofs/IntersectionMoment.lean) proves (7) for arbitrary binary residue trees at prime digit moduli, evaluates the required moment at 13 exactly and combines it with the slope count and [SourceFourier.lean](proofs/SourceFourier.lean). The numerical margins and finite local computations are reproduced by [the independent check](experiments/intersection.py). The use of the bounded-word graph below depends on the [previous finite certificate](repo-latest/docs/R2_AUDIT.md#3-independent-audit-and-the-new-ceiling). The Fourier bounds for the pure word are independent of that graph.

## 1. Results at 13

Use the word \(A=(8,11,16,13,16,11,8,13)\), with cyclic subscripts and maps \(f_i(X)=X(X+A_{i+1})/A_i\). At phase 0 or 4 take \(n\) four-step blocks. At 13 require each block integral with the denominator a unit just before its division by 13. Let \(R_n\) be the resulting residue set modulo \(13^n\). Write \(e_q(t)=\exp(2\pi i t/q)\), using the residue for a local integer. Put
\[
 M_q(r)=\sum_{a=0}^{q-1}|\cos(\pi a/q)|^{2r}
       =q4^{-r}\sum_{0\le j\le 2r,\;j\equiv r\bmod q}\binom{2r}{j},
 \qquad \alpha=\log_{13}2,
 \qquad \delta=\frac{\log(2/M_{13}(33))}{198\log13}.
\]

**Theorem 1.** For \(13\nmid h\), the normalized Fourier coefficient satisfies
\[
 2^{-n}\left|\sum_{x\in R_n} e_{13^n}(h x)\right|
 \ll (n+1)^{1/66}13^{-\delta n},
 \qquad \delta>0.0008691.                                      \tag{1}
\]
At nonzero frequency modulo \(13^n\) replace \(n\) on the right by \(n-v_{13}(h)\). This gives exponential cancellation for the individual sums from [Round 1 §8](repo-latest/docs/THEORY_REPORT.md#8-a-one-prime-quantitative-target-for-excluding-the-integer).

**Theorem 2.** With
\[
 \gamma=(\alpha-\delta)/(1-\delta)<0.269604,
\]
the number of integers in an interval of length \(X\ge2\) in the full 13-tree is \(O(X^\gamma(1+\log X)^2)\). More generally the number of initial denominators in such an interval for actual positive reduced paths staying at numerators between 2 and 36 for \(N\) fresh steps is
\[
 O(X^\gamma(1+\log X)^C)\qquad (N\ge C'\log X) .                 \tag{2}
\]
Here \(C,C'\) are absolute and can be very large. In particular this is \(O(X^{0.26961})\), improving the exponent \(\log_{13}2=0.270238\ldots\) and extending the uniform bound through ceiling 36. Any fixed number of fresh steps before this segment is allowed at a fixed starting numerator, changing the constants. There is no uniform bound here for an arbitrarily long initial segment with no ceiling.

### 1.1. The branch derivatives

Set \(p=13\), and for \(s=0,4\) put \(P_s=p f_{s+3}\circ f_{s+2}\circ f_{s+1}\circ f_s\), meaning that the final output is multiplied by \(p\). These polynomials have coefficients in \(\mathbb Z_p\). At \(x\bmod p\) test that the input to the last map is \(-A_{s+4}\bmod p\). This is forced by the unit condition at the division. The data, in the listed order, are

| \(s\) | admissible \(x\) | \(P_s'(x)\) | \(P_s''(x)\) | \(\kappa_s=-P_s''(x)/P_s'(x)^2\) |
|---|---|---|---|---|
|0|4,11|12,1|6,6|7|
|4|6,9|2,11|8,8|11|

Each residue supplies a branch \(b(z)\) solving \(P_s(b(z))=p z\). Throughout, an **isometry** will mean a power series over \(\mathbb Z_p\) with coefficients tending to zero and reduction modulo \(p\) an affine polynomial of unit slope. It preserves all distances and has an inverse of the same kind. Indeed if \(H(x)=a+c x+pL(x)\) with \(c\) a unit, iterating \(x\mapsto c^{-1}(y-a-pL(x))\) converges coefficientwise, uniformly in the coefficient norm, to the inverse. Such series compose, and their divided differences are integral series in two variables.

At a representative \(x\) of an admissible class, \(P_s(x+p t)/p\) is an isometry. Thus \(b(z)=x+pH(z)\) with \(H\) an isometry. The two branches at a given level satisfy \(\bar b=-A_{s+1}-b\) exactly by reflection in the first quadratic. Their normalized derivatives \(\lambda_b=b'/p=1/P_s'(b)\) have opposite signs. For any unequal inputs \(y,z\),
\[
 \frac{\lambda_b(y)-\lambda_b(z)}{(y-z)\lambda_b(z)}
       \equiv p\kappa_s\pmod {p^2}.                             \tag{3}
\]
Indeed the divided difference of \(b\) is \(p/P_s'(x)\bmod p^2\), and the divided difference of \(P_s'\) at the branch values is \(P_s''(x)\bmod p\).

We prove (1) also for a larger class of trees. The levels can be any fixed sequence of types 0 and 4, selected independently of the branch bits. Allow a bounded number \(J\) of fixed isometries inserted at prescribed gaps, including the two ends. They may vary with \(n\), while their number is bounded independently of \(n\). Each word gives a composition in order from outermost to innermost, evaluated at zero. Its residue modulo \(p^n\) does not depend on the final argument. Two words first differing after \(j\) common letters have difference of valuation exactly \(j\). Hence the residues form a full binary tree of digits in increasing order of significance. The implicit constant in (1) can depend on \(J\).

For a prefix map \(L\) of length \(a\) (counting only branches) put \(\Lambda_L=L'/p^a\). This is a unit series constant modulo \(p\), by composition of the normalized maps. If \(L\) ends in a branch of type \(s\) with no trailing isometry, its normalized derivative satisfies (3). Indeed for \(L=L_0\circ b\) one has \(\Lambda_L=(\Lambda_{L_0}\circ b)\lambda_b\), and the first factor has divided differences divisible by \(p^2\).

Now take equal-length words \(u,u'\) with common suffix of length \(l\) and opposite bits just before that suffix. Denote their maps by \(U,U'\). Assume the differing position has a preceding branch without an intervening isometry. Then
\[
 v_p\left(\frac{\Lambda_U(y)}{\Lambda_{U'}(y)}
            -\frac{\Lambda_U(z)}{\Lambda_{U'}(z)}\right)
        =v_p(y-z)+l+2.                                         \tag{4}
\]
Write the maps \(L\circ b\circ T,\ L'\circ\bar b\circ T\). At input \(w=T(y)\) or \(T(z)\) their derivative ratio is \(-\Lambda_L(b(w))/\Lambda_{L'}(\bar b(w))\). First compare the values of numerator and denominator separately, dividing each difference by its value at the second input. By (3) these relative differences, divided further by \(b(T(y))-b(T(z))\), are respectively \(p\kappa_s\) and \(-p\kappa_s\) modulo \(p^2\), where \(s\) is the type preceding the differing letter. Their difference has valuation one. Taking the quotient changes this difference by a unit, giving (4).

### 1.2. Collision bound and digit moments

Let \(n=3m+d\), \(0\le d<3\). Split a uniform word into independent parts \(u,v,w\) of lengths \(m+d,m,m\) and write \(U,V,W\) for their maps. Each inserted isometry is assigned to just one adjacent part. Every map of length \(a\) is a constant plus \(p^a\) times an isometry. A first-order expansion about \(V(0)\) therefore gives
\[
 U(V(W(0)))\equiv U(V(0))+p^{2m+d}
       \underbrace{\Lambda_U(V(0))\Lambda_V(0)}_{c(u,v)}
       \underbrace{\frac{V(W(0))-V(0)}{p^m\Lambda_V(0)}}_{Y_v(w)}
       \pmod {p^n}.                                           \tag{5}
\]
The final normalized variable \(Y_v\) is a full binary digit tree for each fixed \(v\). Its conditional Fourier transform will be denoted by \(\widehat\mu_v(t)=\mathbb E_w e_{p^m}(tY_v(w))\).

Let \(\nu_v\) be the distribution of \(c(u,v)\bmod p^m\) over \(u\). We claim
\[
 \mathbb E_v\sum_t \nu_v(t)^2\ll_J(m+1)2^{-m}.                   \tag{6}
\]
To see this, condition on the first bit of \(u\) and all bits immediately after an inserted isometry of \(U\). The squared norm of the mixture is bounded by the average squared norm. Within each conditioning, a pair \(u,u'\) agrees everywhere with probability at most \(2^{J+1-m-d}\). A last differing position with common suffix length \(l\) has probability at most \(2^{J+1-l}\). For that pair the collision at \(v\) requires \(\Lambda_U(V(0))/\Lambda_{U'}(V(0))\equiv1\bmod p^m\). By (4) the eligible \(V(0)\)'s lie in at most one residue class modulo \(p^{\max(0,m-l-2)}\). Its mass is at most \(2^{-\max(0,m-l-2)}\). Summation proves (6).

For **any** uniform binary digit tree of depth \(m\) with transform \(\widehat\mu\),
\[
 \sum_{t\bmod p^m}|\widehat\mu(t)|^{2r}\le M_p(r)^m.              \tag{7}
\]
The sum is \(p^m\) times the probability that two independent sums of \(r\) samples agree modulo \(p^m\), by finite Fourier orthogonality. Condition on all previously sampled digits. At each new digit the carry is fixed and the \(2r\) independent choices are each uniform on two distinct digits. At frequency \(a\) each such factor has absolute value \(|\cos(\pi a d/p)|\) for a nonzero digit difference \(d\). Hölder's inequality over \(a\) bounds the product sum by \(M_p(r)\), since multiplication by \(d\) permutes the frequencies. The conditional probability of any prescribed digit is thus at most \(M_p(r)/p\). Iterating proves (7).

Take absolute values after averaging over \(w\) in (5). Jensen, followed by Cauchy–Schwarz over \((v,t)\), gives for \(p\nmid h\)
\[
 \left|\mathbb E_{u,v,w} e_{p^n}(h U(V(W(0))))\right|^{2r}
 \le \left(\mathbb E_v\sum_t \nu_v(t)|\widehat\mu_v(ht)|^r\right)^2
 \le \left(\mathbb E_v\sum_t \nu_v(t)^2\right)
      \left(\mathbb E_v\sum_t|\widehat\mu_v(ht)|^{2r}\right)
 \ll_J (m+1)(M_p(r)/2)^m.
\]
Taking \(r=33\) proves (1). Projection to smaller moduli truncates the tree uniformly, giving the same result with reduced depth at imprimitive frequencies.

**Formal scope.** For \(n=3m\) the Lean theorem \(\mathrm{block\_decay13}\) bounds the 66th power of the normalized character sum in (5) by
\[
4(m+1)\left(\frac{94909760103907760700}{147573952589676412928}\right)^m.
\]
The hypotheses are finite residue data. They consist of a separated binary enumeration of the middle nodes, the two reflected relative differences used to prove (4), and an arbitrary binary digit tree \(Y_v\) for each \(v\). The frequency unit can be absorbed into the constant term and slope in (5), preserving the reflected data by multiplying both common factors by that unit. No Fourier estimate is assumed. The proof of (7) in Lean splits each new modulus \(p q\) into frequencies \(z+p j\), expands the even moment by orthogonality over \(j\), and applies Hölder over \(z\) to the remaining weights. The connection from the actual analytic inverse maps to these finite data, arbitrary insertions, imprimitive frequencies and counting applications remains on paper.

### 1.3. From Fourier decay to integer counts

For an interval of at most \(X+1\) consecutive integers the count in a depth-\(n\) tree is
\[
 \ll_J 2^n\left((X+1)p^{-n}+(n+1)^2 p^{-\delta n}\right).        \tag{8}
\]
Indeed the normalized geometric sum at \(0<|h|\le p^n/2\) is \(O(1/|h|)\), dividing by \(p^n\). Frequencies of valuation \(j\) cost \(O((n+1)p^{-j})\) in this norm. Use (1) at depth \(n-j\) and sum the convergent geometric majorant of ratio \(p^{\delta-1}\). At
\[
 n_*=\left\lceil\frac{\log_p X}{1-\delta}\right\rceil
\]
both terms in (8), with the \(2^n\) factor, are \(O_J(X^\gamma(1+\log X)^2)\). Deeper trees can first be truncated. This use of resolutions **beyond** the integer scale yields the strict improvement in the counting exponent.

## 2. A uniform estimate through ceiling 36

Here are details for (2), including the issue of arbitrarily long delays before a change of word.

### 2.1. A bounded number of changes

Use the rank certificate from [Round 2 §3](repo-latest/docs/R2_AUDIT.md#3-independent-audit-and-the-new-ceiling). At each pass a finite genuine segment can traverse at most the number of graph vertices in discarded edges, since each such edge strictly increases a nondecreasing rank. Split at those edges, keeping the discarded steps as exceptions. Each remaining segment lifts from its first vertex to the next refinement because all residue sets are initialized there and the actual path provides the local witnesses. Repeating for the four passes gives **an absolute bound on the number of exceptional steps and remaining segments**, for finite paths of arbitrary length. Multiplying the four bounds (one plus the number of vertices) already suffices to bound the number of pieces between removed edges. The lengths of the pieces remain unrestricted.

The final segments project onto rotations of \(A\), \(C=(19,20,29,20,19,34,25,34)\), \(D=(16,19,32,29,26,23,34,29)\), or the spurious word \(W\) of that certificate. A \(W\)-piece of length at least 19 would contain the forbidden length-ten rotation. Count all its edges as exceptions. Cancellations on the other segments equal 1. For a total length \(L\) this leaves only \((L+1)^{O(1)}\) possible specifications of words, phases, lengths and exceptional edges.

### 2.2. Two usable primes

At least half the nonexceptional steps belong to \(A,D\) together or to \(C,D\) together. In the former case use \(p=13\), in the latter \(p=29\). These selected words will supply full binary levels. Within each selected piece take blocks starting just after a division by \(p\) and ending with the next division by \(p\). Treat incomplete ends and the last complete block as exceptional individual quadratics, costing only a bounded number of steps per piece. The last block supplies the lookahead for discarding critical branches. For the additional types, the data in the notation of §1.1 are

| \(p\) | word, start | steps | admissible regular roots | \(P'(x)\) | \(P''(x)\) | \(\kappa\) |
|---|---|---|---|---|---|---|
|13|\(D,5\)|8|6,12|3,10|2,2|7|
|29|\(C,3\)|8|14,25|20,9|13,13|7|
|29|\(D,0\)|4|14,25|14,15|20,20|7|
|29|\(D,4\)|4|9,26|21,8|19,19|21|

At \(D,5\) the critical candidate 9 maps to 7 modulo 13 for every lift, failing the next block. At \(D,0\) the critical candidate 5 maps to 14 modulo 29 for every lift, failing \(D,4\). All other displayed rows have no critical candidate. Both pairs at each prime, including the original \(A\) rows for 13, have the necessary reflection and nonzero \(\kappa\). The proof of (1) applies without alteration at 29, with
\[
 \alpha_{29}=\log_{29}2,\qquad
 \delta_{29}=\frac{\log(2/M_{29}(164))}{984\log29},\qquad
 \gamma_{29}=\frac{\alpha_{29}-\delta_{29}}{1-\delta_{29}}<0.205743.
\]
In particular the \(C,D\)-heavy specifications alone give \(O(X^{0.20575})\).

It is important to account for the *unselected* word as well. At 13 this is \(C\), at 29 it is \(A\). There is no division by the selected prime on this piece. Align to phase zero, treating the incomplete ends and first two periods as exceptional quadratics (or the whole piece if shorter). The phase-zero return on all residues has the following data modulo \(p\).

| word | \(p\) | image after two periods | derivatives at these fixed points |
|---|---|---|---|
|\(C\)|13|0,2|1,8|
|\(A\)|29|0,7|1,18|

Each remaining run of full periods, however long, acts on the indicated residue balls with unit derivative. A polynomial with integral coefficients and unit derivative on a residue ball maps it bijectively to a residue ball. To see this, subtract the image of the center and divide by \(p\). The resulting function evaluated at the center plus \(p z\) is an isometry in \(z\). We can therefore use a bounded number of such maps in addition to the exceptional quadratics. This argument uses the derivative at the final fixed residues only. The first periods can have critical points.

### 2.3. Pullback with critical points

Regard a depth-\(n\) tree as the union of its residue balls in \(\mathbb Z_p\), with the inserted isometries of §1.1 allowed. Work backwards from the full ball \(\mathbb Z_p\) at the endpoint. Pullback by selected regular blocks prepends binary letters. Three observations handle the other maps.

* Intersecting a depth-\(n\) tree with a ball of depth \(r\le n\) fixes at most one length-\(r\) prefix. If it exists, translating and scaling the ball to \(\mathbb Z_p\) leaves a depth-\(n-r\) tree with at most one extra initial isometry. The fixed prefix is a constant plus \(p^r\) times an isometry.
* A map \(z\mapsto c+p^h H(z)\) for an isometry \(H\) can be covered by \(h\) free binary levels and at most two isometries, **even for an arbitrary input subset**. Pick one fixed word \(V_*\) of length \(h\), and write \(V_*=v+p^h J_*\). Then the desired map equals translation by \(c-v\) after \(V_*\circ J_*^{-1}\circ H\). Enlarge by allowing all words of that length in place of \(V_*\).
* For a map of a depth-one ball onto a depth-one ball as at the end of §2.2, these two observations give a pullback cover of the same depth, via the inverse isometry on normalized balls. At depth zero we can simply keep the full ball.

An exceptional single step is a quadratic \(G(x)=x(x+r_0)/d\), with \(r_0=g a'\), \(d=a g\) and \(e=v_p(d)\le1\) for this ceiling. Indeed \((a,g)=1\), \(g<a\), \(a\le36\). For \(n\ge1\) let \(j_*=\lceil(n+e-1)/2\rceil\). The ball centered at \(\xi=-r_0/2\) of depth \(j_*\) can be kept in full. For \(0\le j<j_*\), \(1\le u<p\), write
\[
 x=c+p^{j+1}z,\quad c=\xi+p^j u,\qquad
 G(x)=G(c)+p^{2j+1-e}\frac{2u z+p z^2}{d/p^e}.
\]
The final fraction is an isometry and \(0\le t=2j+1-e<n\). Skip nonintegral output balls. For the others, intersect with the target tree and pull back on normalized balls. Restoring \(j+1\) digits as above gives a cover by a tree of depth
\[
 n-t+j+1=n-j+e\ \ge\ (n-1)/2 .
\]
This yields \(O_p(n+1)\) trees of depth at least \((n-1)/2\) with a bounded increase in the number of inserted isometries. At depth zero keep the full ball.

There are \(\ge L/16-O(1)\) selected regular blocks and only a bounded number of exceptional quadratics and unselected runs. Thus all pullbacks together give \((L+1)^{O(1)}\) trees of depths between \(c L-O(1)\) and \(O(L+1)\), for an absolute \(c>0\), with boundedly many inserted isometries. This also accounts for the number of specifications in §2.1. Truncate the original path to \(L=\lceil K\log X\rceil\) steps for a sufficiently large absolute \(K\). All resulting tree depths reach \(n_*\) of §1.3 at their respective primes for large \(X\). Apply (8) and sum, obtaining (2). For a fixed additional initial length and fixed initial numerator the extra quadratics have bounded coefficients and finitely many possible symbols. To handle fixed larger \(e\), subdivide the finitely many shells with \(2j+1-e<0\) into balls of depth \(h\ge j+1\) with \(j+h-e\ge0\). Then use the identical expansion with \(t=j+h-e\) and \(p^{h-j}z^2\) in the numerator. The constants can absorb all bounded depths.

## 3. Simultaneous discrepancy and the unresolved signed sum

For the exact legal classes \(E_N\) of \(A\) let
\[
 Q=4(2^{10}11^2 13^2)^N,\qquad H=512^N/4.
\]
The local descriptions and sizes used here are those of [Round 1 §6](repo-latest/docs/THEORY_REPORT.md#6-exact-local-inverse-trees-and-periodicity).

**Theorem 3.** If \(I\) is any interval of consecutive integers, then
\[
 \left|\frac{\#\{x\in I:x\bmod Q\in E_N\}}{H}-\frac{|I|}{Q}\right|
 \ll (N+1)^2\exp(-\eta N),                                    \tag{9}
\]
where
\[
 \begin{split}
 \delta_{11}&=\frac{\log(\sqrt8/M_{11}(13))}{78\log 11},\\
 \delta_2&=\frac{\log(16/(M_8(5)^2M_4(5)^2))}{300\log2},\\
 \eta&=10\delta_2\log2+2\delta_{11}\log11+2\delta\log13
     >0.06065.
 \end{split}
\]
The same argument gives the individual Fourier estimates below. In particular the discrepancy bound is uniform in the center.

### 3.1. At 11

The successive normalized blocks are a two-step initial block at 0, then alternating four-step blocks at 2 and 6, ending at a phase-2 block. For \(P=11\) times the block map, the data are

| start | roots | \(P'\) | \(P''\) | \(\kappa\) |
|---|---|---|---|---|
|0|2,9|3,8|2,2|1,1|
|2|4,5|5,6|8,8|1,1|
|6|1,3,6,8|10,3,8,1|2,8,8,2|9,4,4,9|

The critical candidate 10 at phase 6 is excluded by the next block. There are \(2N\) digits. At any truncated depth \(n\le2N\), a contiguous group of \(m\) levels has \(\asymp (\sqrt8)^m\) choices. At the last differing position of two words, if the two \(\kappa\)'s differ, (3) gives valuation \(l+1\) in (4) after subtracting \(v_p(y-z)\), since preceding factors change the relative divided difference only modulo \(p^2\). Otherwise the letters are reflections. The proof of (4) now uses the sum of the previous \(\kappa\)'s, a unit since \(9+9,9+4,4+4\) are all nonzero modulo 11 and the other types have \(\kappa=1\). Condition away a difference at the first letter as before. Bound (6) thus holds with \(2^{-m}\) replaced by \((\sqrt8)^{-m}\). The four-way choices in the digit moment are mixtures of uniform pairs, so (7) is unchanged. With \(r=13\) this proves the normalized coefficient bound
\[
 O((n+1)^{1/26}11^{-\delta_{11} n})
\]
at effective depth \(n=2N-\min(2N,v_{11}(h))\).

### 3.2. At 2

Write the initial input \(x=13+16z\). After the first step use the coordinate \(t=(f_0(x)-1)/2\), an isometry in \(z\). Its inverse has derivative with divided differences divisible by 8, as follows by differentiating the inverse of the quadratic \(z\mapsto (x(x+11)-8)/16\), whose second derivative is 32. After this, pair the odd phases \(s=1,3,5,7\) with the next even phase. For \((a,b,c)=(A_s,A_{s+1},A_{s+2})\), let \(j=v_2(b)-1\in\{2,3\}\), take the input denominator \(1+2t\) and define
\[
 u(t)=\frac{(1+2t)(1+2t+b)}a,\qquad
 P(t)=\frac{u(t)(u(t)+c)-b}{4}.
\]
The output coordinate is \(P(t)/2^j\). The coefficients of \(P\) are integral at 2, its derivative \((2u+c)(2t+1+b/2)/a\) is odd on \(\mathbb Z_2\). The two roots modulo \(2^j\) are 3,4 for \(j=3\), and 0,3 for \(j=2\). In both cases they differ by a unit. Each inverse branch \(B\) is a constant plus \(2^j\) times an isometry. The reflection \(t\mapsto-1-b/2-t\) exchanges the two branches, so again their normalized derivatives are opposite. The sequence of block precisions is \(3,3,2,2\) repeated, truncated at \(4N-1\) blocks, totaling \(10N-2\) digits after the first four fixed digits.

For \(\lambda=B'/2^j\) and unequal inputs we have
\[
 \frac{\lambda(y)-\lambda(z)}{(y-z)\lambda(z)}
    \equiv 2^{j+1}\left(-\frac{2+c}{a}\right)
          \pmod {2^{j+3}}.                                      \tag{10}
\]
Indeed the divided difference of \(P'\), divided by 2, is \((2+c)/a\bmod4\) since the divided difference of \(u\) is divisible by 4. At the two branch values, the divided difference of \(P\) is \(P'(B(y))\bmod4\), whose square is 1 modulo 4. Using \(\lambda=1/P'(B)\) gives (10). For a prefix ending in this branch, the normalized derivative still satisfies (10) because the normalized derivative of the previous prefix has divided differences divisible by 8, and composition with \(B\) adds \(j\) powers of 2. This holds inductively starting with the initial inverse isometry.

In the reflected difference calculation of (4), the two previous relative differences have opposite leading signs. Their difference after dividing out the branch difference now has valuation exactly \(j_{\rm prev}+2\), since twice an odd number is 2 modulo 4. Thus (4) holds with \(l+2\) replaced by \(l+j_{\rm current}+j_{\rm prev}+2\), measuring \(l\) in bits. This shift above \(l\) is at most 8. The first differing position in the reverse comparison is again conditioned not to be the very first letter of the word.

At effective depth \(n\) after removing the four fixed digits, a last partially used block simply supplies two classes differing by an odd number modulo the remaining power of 2. For large \(n\), choose a suffix \(w\) of \(m=n/3+O(1)\) bits including any partial block, then preceding full blocks \(v\) totaling between \(m\) and \(m+2\) bits. The outer \(u\) has \(m+O(1)\) bits. In (5) the first-order formula still holds, since the middle precision is at least that of the suffix. The three parts have \(\asymp 2^{2m/5}\) choices each, and any internal segment of precision \(l\) has \(\asymp 2^{2l/5}\) choices. Thus (6) is \(O((m+1)2^{-2m/5})\). In (7) use one block at a time, with frequency modulus 4 or 8. Each difference of the two children is a unit in that modulus, even after normalization by the middle map. The bound is \(O_r((M_8(r)^2 M_4(r)^2)^{m/10})\). A partial end affects only the constant. Taking \(r=5\) gives a normalized coefficient bound \(O((n+1)^{1/10}2^{-\delta_2 n})\). Replacing \(n\) here by \(10N+2-\min(10N+2,v_2(h))\) changes only a constant.

### 3.3. The signed target

By CRT the joint normalized Fourier transform is a product of the local ones at frequencies multiplied by units. For \(p=2,11,13\), set \(k_p=v_p(Q)\) and group nonzero frequencies by \(j_p=\min(k_p,v_p(h))\). In the range \(0<|h|\le Q/2\), the sum of \(1/|h|\) in a group is \(O((1+\log Q)/\prod p^{j_p})\). As in (8) the three geometric sums of ratios \(p^{\delta_p-1}\) converge, with \(\delta_{13}=\delta\). The exponent of the polynomial factor is at most \(1+1/10+1/26+1/66<2\). This proves (9).

For the joint triangular statistic from [Round 2 §2.3](repo-latest/docs/THEORY_REPORT_R2.md#23-signed-short-representatives), integrating interval counts gives
\[
 T_{E_N}=1+O(H(N+1)^2\exp(-\eta N)+H/Q).
\]
The error can grow exponentially because \(\log512>6\). The normalized Fourier estimate by itself does not give the required signed cancellation. Indeed, Parseval gives a limitation for a uniform bound at **all primitive frequencies**. For a local uniform set with \(H_p\) final classes and \(H_p'\) after removing the last digit, the sum of squared normalized coefficients over primitive local frequencies is
\[
 p^{k_p}/H_p-p^{k_p-1}/H_p'.
\]
The projections are uniform and \(H_p/H_p'\) is respectively 1,2,2 for \(p=2,11,13\). Multiplying shows a joint primitive coefficient has magnitude \(\gg H^{-1/2}\). This argument does not exclude stronger bounds on special frequency ranges or cancellation in a signed sum.

For reference, the argument of §1 also applies to the toy maps \(x(x+r_0)/p\) with odd \(p\nmid r_0\). The roots are \(0,-r_0\), with constant \(\kappa=-2/r_0^2\pmod p\). For \(p=3\), using moment parameter 2 gives \(\delta_3=\log(2/M_3(2))/(12\log3)\) and integer-count exponent less than 0.61409 after allowing for logarithms.

The zero-cancellation condition on \(A\) makes all chosen labels pairwise coprime and coprime to the initial denominator, including both factors in the phase-1 split. For a finite legal prefix the same statement follows from the step equations alone. It imposes no additional finite filtering beyond the legal classes. I do not know how to use these fresh primes to exclude an isolated diagonal integer. Neither Theorem 2 nor Theorem 3 resolves that intersection.

## 4. Every incoming prime on a periodic word

Here is a further application of the absence of cancellation on the eight phases. It uses an established finite-field theorem, [J. Juul, *The image size of iterated rational maps over finite fields*, Theorem 2.1, page 5](https://arxiv.org/pdf/1706.07458#page=5). The input about image sizes is independent of the abc preprint.

**Theorem 4.** Suppose the reduced symbols \((a_i,g_i)\) are periodic of period \(L\) on a fresh positive trajectory, using indices from the start of that tail. Take \(S\) to be the primes dividing some \(a_i g_i\). For any prime \(p\notin S\) of \(d_i\),
\[
 p\ \ge\ \left(\frac{1}{2L\log 2}-o(1)\right)i\log\log i.       \tag{11}
\]
The estimate holds uniformly over prefixes of the fixed word for which the given step is present. On an infinite trajectory the part of \(d_i\) supported on \(S\) is eventually bounded. On \(A,C,D\), every prime in every label on the infinite word is outside \(S\), so the bound is for the **least** prime, with coefficient \(1/(16\log 2)\). In particular this applies to each of the two phase-1 factors on \(A\).

### 4.1. Critical images for arbitrary fresh words

In fact this ingredient needs no periodicity. Write \(r_i=g_i a_{i+1}\), \(q_i=a_i g_i\). The maps on reduced denominators are
\[
 T_i(X)=X(X+r_i)/q_i,
 \qquad w_i=T_i(-r_i/2)=-r_i^2/(4q_i).
\]
For any positive length \(k\), consider \(\Phi=T_{k-1}\circ\cdots\circ T_0\). The \(k\) rational numbers
\[
 z_i=T_{k-1}\circ\cdots\circ T_{i+1}(w_i),\qquad 0\le i<k,
\]
are pairwise distinct. To compare \(i<j\), choose a prime \(\ell\mid a_i\). Since \((r_i,a_i)=1\), the value \(w_i\) has negative valuation, at most \(-3\) if \(\ell=2\). For a value of negative valuation, \(T_t\) sends valuation \(v\) to \(2v-v_\ell(q_t)\). Hence at the output of step \(j\) the propagated value has valuation strictly below \(-v_\ell(4)-v_\ell(q_j)\), which is a lower bound for the valuation of \(w_j\). The strict inequality persists since a nonnegative input valuation gives output valuation at least \(-v_\ell(q_t)\). This proves distinctness. The argument includes arbitrary cancellations. [IntersectionCritical.lean](proofs/IntersectionCritical.lean) proves this rational distinctness statement for every finite word with \(a_i>1\), \(g_i,r_i>0\), and \((a_i,r_i)=1\). Reduction modulo large primes and the field theory below are paper arguments.

If the numerators and cancellations in the word, including the last output numerator, are bounded by \(H\ge2\), the maximum logarithmic height of the \(z_i\) is at most \(C2^k\log H\) for an absolute \(C\). Indeed for a rational \(a/b\) the next numerator and denominator before cancellation have maximum magnitude at most \((1+r_t+q_t)\max(|a|,|b|)^2\). The initial critical values also have logarithmic height \(O(\log H)\). Thus for any prime with \(2^k\log H\le c\log p\) for a sufficiently small absolute \(c>0\), all coefficients reduce with the same degrees, \(p\) is odd, and the \(z_i\)'s stay distinct modulo \(p\). To check the latter, the absolute cross differences between rational representatives are at most \(2\exp(2C2^k\log H)<p\). Shrink \(c\) further to have \(2^{2^k}\le p^{1/8}\).

### 4.2. The image set

Over \(\overline{\mathbb F}_p(t)\) the splitting group of \(\Phi(X)-t\) is the entire automorphism group of the depth-\(k\) binary tree, of order \(2^{2^k-1}\). This concerns a transcendental target, so it does not contradict splitting over a fixed target such as zero. Here is the proof. The roots over successive levels of the inverse tree give an embedding into that group. Factor \(\Phi=G\circ T_0\). By induction the group on the roots of \(G(X)-t\) is full. Restriction onto that splitting field is surjective. At \(t_0=G(w_0)\), the polynomial \(G(X)-t_0\) has only simple roots since every finite critical value of \(G\) is among \(z_1,\ldots,z_{k-1}\), by the chain rule. In formal power series in \(s=t-t_0\) over the algebraic closure, all these roots lift uniquely by the unit derivative. The lift starting at \(w_0\) differs from it to order exactly one. Solving \(T_0(X)=Y\) now requires \(\sqrt{q_0(Y-w_0)}\). All roots except the distinguished one use ordinary power series square roots of units, by the same lifting argument. The distinguished one uses \(\sqrt{s}\) times a unit. The involution \(\sqrt{s}\mapsto-\sqrt{s}\) fixes the base and permutes the full collection of roots, inducing a single transposition on one bottom pair. Conjugation gives the swaps at all bottom pairs, since the preceding group is transitive. This proves the induction, starting at depth zero with the trivial group.

The arithmetic splitting group embeds into the same tree group and contains the geometric group, so they coincide. In particular the extension has no enlarged constant field. Its order is a power of two, hence it is tame. The fraction \(P_k\) of tree automorphisms fixing a leaf satisfies \(P_0=1\), \(P_{n+1}=P_n-P_n^2/2\) by conditioning on the root permutation and then the two independent subtrees. Consequently \(1/P_{n+1}\ge1/P_n+1/2\), giving \(P_k\le2/(k+2)\).

Apply [Juul, Theorem 2.1](https://arxiv.org/pdf/1706.07458#page=5) with a **single** polynomial \(\Phi\) of degree \(2^k\) and iterate parameter one. Its absolute error bound and the preceding group computation give the following for all words in §4.1 with the stated bound on \(2^k\log H\):
\[
 \#\Phi(\mathbb F_p)\le P_k p+O(2^k\,2^{2^k}\sqrt p)
 \le \frac{2p}{k+2}+O(p^{5/8}\log p).                          \tag{12}
\]
Passing to the affine image only removes infinity. In particular for any fixed ceiling one can take \(k=\log_2\log p+O_H(1)\), obtaining a uniform bound \((2\log 2+o(1))p/\log\log p\) on the image of any such word. This estimate for a specified word requires neither recurrence nor a diagonal input.

### 4.3. From first hits to the least prime

Take the repeated word of period \(L\). At \(p\notin S\), zero is absorbing for the denominator and \(a_i d_i=b_i+r_i\) with \(r_i\) a unit. Thus if \(p\mid d_i\), the first zero denominator residue is exactly at \(i+1\). Before this, the residues \(b_0,b_L,b_{2L},\ldots,b_{L\lfloor i/L\rfloor}\) are pairwise distinct. An equality would repeat the future over the available common length and force a zero strictly earlier. This also proves \(p>\lfloor i/L\rfloor\). All but \(O(k+1)\) of these residues lie in the image of the same length-\(k\) word ending at phase zero, by periodicity. Use (12) at fixed \(H\). It gives
\[
 i/L\le (2\log 2+o(1))p/\log\log p.
\]
The preliminary linear lower bound on \(p\) gives (11).

Finally, on an infinite word let \(p\in S\) and \(E=\max_i v_p(g_i)\). If a label has valuation greater than \(E\), the next denominator exponent is greater than \(E\) by the valuation persistence law. More explicitly, unequal valuations in \(b_i,d_i\) give the larger as the output exponent, and equality above \(E\) would make \(p^{E+1}\mid g_i\). That denominator exponent then stays above \(E\). Since \(v_p(r_t)\) is also bounded, an occurrence of \(v_p(d_i)>\max(E,\max_t v_p(r_t))\) can happen at most once. Indeed all subsequent labels have valuation exactly \(v_p(r_t)\) by the linear step and reduction. This bounds the late \(S\)-part. When \(g_i=1\), every such \(p\) divides a recurrent numerator and cannot enter the denominator at all. This proves Theorem 4.
