# Four-prime obstruction to extremal purity, with a five-prime local construction

For a positive fresh tail, let the reduced numerators and denominators, choices and cancellations be \(a_i,b_i,d_i,g_i\). Thus
\[
 a_i d_i=b_i+g_i a_{i+1},\qquad g_i b_{i+1}=b_i d_i,\qquad
 0<g_i a_{i+1}<2a_i,\qquad \gcd(a_i,b_i)=1.
\]
Here \(b_i,d_i,g_i\) are odd, consecutive numerators are coprime and have opposite parity, and \(\gcd(a_i,g_i)=1\). On an infinite tail \(a_i\ge2\) since a unit numerator would terminate. Set \(\rho=\log_3 2,\ c_0=1-\rho\). The count \(P_{N,N}\) is the number of \(i<N\) for which all primes of \(d_i\) exceed \(N\) and avoid \(G_N=\prod_{i<N}g_i\).

## 1. A necessary escape from four primes

**Theorem.** Along any subsequence \(N\to\infty\) of a single infinite orbit with \(P_{N,N}/N\to c_0\), partition the vertices \(0,\ldots,N\) arbitrarily into \(o(N)\) consecutive blocks. Assign a set of at most four primes to each block and let \(S_i\) denote the set assigned to the block containing \(i\). Then
\[
 \liminf\frac{\#\{0\le i\le N:\ \exists p\notin S_i,\ p\mid a_i\}}{N}
 \ \ge\ \frac{\rho-1/2}{6}>0 .
\]
Even the partition and prime sets may vary with the horizon. There is no rise restriction. Moreover for every fixed \(L\ge256\) a positive fraction of \(L\)-edge windows must use at least five distinct primes in their numerators.

**Input from [R2_PURITY](R2_PURITY.md), §3.** Let \(v_i=v_3(g_i)\). Call an edge regular if \(g_i=1,3\), or \(g_i=9\) with \(3\nmid b_{i+1}\). On the specified subsequence there are \(o(N)\) irregular edges and their total \(\sum\log g_i\) is \(o(N)\). Also,
\[
 \sum_{i<N}v_i=\rho N+o(N),\qquad
 \sum_{i<N}\log\frac{2a_i}{g_i a_{i+1}}=o(N).
\]
These deductions use the *same* prefix counts \(P_{N,N}\). All limits below are along that subsequence.

**Sparse families uniformly in the prime.** For each prime \(p\) put
\(\mathcal A_p=\{p^k,2p^k:k\ge0\}\). For each fixed lag \(r\ge1\), there are only \(o(N)\) pairs \((i,i+r)\) with both numerators in some common \(\mathcal A_p\), even with \(p\) varying by pair. Indeed except on \(o(N)\) windows \([i,i+r]\) every edge is regular. In such a window \(a_{i+r}/a_i\) is strictly below \(2^r3^{-j}\), \(0\le j\le2r\), and the log gap tends to zero in density by the second sum above. But ratios in a common family lie in
\[
                 \{2^e n,2^e/n:n\ge1\text{ integral},\ |e|\le1
                                      \text{ integral}\}.
\]
This set is discrete on every compact subinterval of \((0,\infty)\), hence uniformly separated on the log scale from each of the finitely many targets *from below*, even if a target itself belongs to the set.

### Reciprocity on an alternating run

Consider \(n\) consecutive regular edges for which even numerators all have the same prime support \(S_E\) and odd numerators all have the same prime support \(S_O\), disjoint, with every even numerator divisible by 4. Then
\[
                      \sum_{\rm run} v_i\le n/2+4.                 \tag{1}
\]
Only \(n\ge3\) needs proof. At every internal middle index \(\ell\),
\[
 a_{\ell-1}d_{\ell-1}^2+g_{\ell-1}g_\ell a_{\ell+1}
       =g_{\ell-1}a_\ell(d_{\ell-1}+d_\ell)
       \equiv0\pmod {2a_\ell}.                                    \tag{2}
\]

Choose *any* internal even-numerator middle \(i\) and *any* internal odd-numerator middle \(j\). Write
\[
 \begin{aligned}
 s&=(v_{i-1}+v_i)\bmod2,& D&=a_{i-1}a_{i+1},\\
 t&=(v_{j-1}+v_j)\bmod2,& F&=a_{j-1}a_{j+1}=2^f F',\quad F'\text{ odd}.
 \end{aligned}
\]
In particular \(D\) is odd. If neither support contains \(3\), put \((F/3)=(-1)^x,\ (D/3)=(-1)^y\), using Jacobi symbols. For any odd prime dividing \(F'\), it divides \(a_i\). Multiply (2) at \(i\) by \(a_{i-1}\) and remove the square part of \(g_{i-1}g_i\). This proves that \(-3^sD\) is a nonzero square modulo the prime. The analogous argument at \(j\) applies to every prime of \(D\). Modulo 8 at \(i\) the odd square is 1. Hence
\[
 \left(\frac{-3^sD}{F'}\right)
 =\left(\frac{-3^tF}{D}\right)=1,\qquad -3^sD\equiv1\pmod8.       \tag{3}
\]

If either support contains 3, the edge \(g=3\) is impossible since then both input and output denominators are divisible by 3. Thus \(s=t=0\). Relation (3) still holds, including the square test at 3. At a middle divisible by 3 the outgoing cancellation is 1. With incoming cancellation 9, regularity and the denominator identity force \(v_3(b_{\ell-1})=v_3(d_{\ell-1})=1\). Divide the equality in (2) by 9 before reducing modulo 3. Its right side still contains \(a_\ell\), because \(g_{\ell-1}=9\). With incoming cancellation 1 use (2) directly.

Put \(e=(F'-1)/2,\ d=(D-1)/2\), reduced modulo 2. The mod 8 assertion gives \(d=1+s,\ (2/D)=(-1)^s\). When 3 is absent, the product of the first two symbols in (3) has sign exponent
\[
 e+d+s(e+x+f)+t(d+y)+fs+ed=0\pmod2
\]
by quadratic reciprocity. The \(f\) in the parentheses accounts for \(F'\) in place of \(F\) modulo 3. This simplifies to
\[
                     sx+ty=(1+s)(1+t)\pmod2.                     \tag{4}
\]
When 3 is present, the exponent with \(s=t=0\) is just \(e+d+ed=1\), a contradiction independent of \(x,y\). Thus this case has no such run.

Since \(s=t=0\) is impossible for any pair, one parity of middle numerators has all bits equal to 1. Each middle of the other parity with bit 0 has its two neighbors equal modulo 3. Indeed, if \(s=0,t=1\), (4) gives \(y=0\), hence \(a_{i-1}a_{i+1}\equiv1\pmod3\). The case \(s=1,t=0\) gives \(x=0\) and the same conclusion at \(j\).

Suppose \(g_k=9\) and two further edges lie in the run. Erasure forces \(g_{k+1}=1\), so the bit of middle \(k+1\) is zero. The bit of middle \(k+2\) is then one, so \(g_{k+2}=3\). Consequently \(3\mid b_{k+2}\) and \(3\mid d_{k+1}\). But \(b_k=3B\) with \(3\nmid B\) gives
\[
 b_{k+1}=B(B+3a_{k+1})/a_k\equiv a_k\pmod3,\qquad
 a_{k+2}\equiv-b_{k+1}\equiv-a_k\pmod3 ,
\]
contradicting the required equality of the two neighbors of middle \(k+1\). Thus only the final two edges can have \(g=9\). On the first \(n-2\) edges, pair the consecutive edges straddling each middle of the parity with all bits 1, using pairs contained in the first \(n-2\) edges. Each pair sums to one, at most two edges are unpaired, and each unpaired exponent is at most one. Adding at most four on the final two proves (1).

### Counting the exceptional vertices

First note that **any** run of \(n\) regular edges has \(\sum v_i\le n+1\), since an edge with \(g_i=9\) erases 3 and the next regular edge then has \(g_{i+1}=1\).

Mark every vertex whose numerator has a prime outside its assigned set, and write \(M_N\) for their number. Also mark any remaining vertex with fewer than two primes, or with exactly two and 2-adic valuation one. Each extra mark in a block lies in some \(\mathcal A_p\) with \(p\) assigned to that block. The extra marks cost \(o(N)\). Indeed for fixed \(R\) split each block into intervals of at most \(R\) vertices, all but the last of size \(R\). Except on \(o(N)\) such intervals by the uniform lag result, each of at most four families occurs at most once. Thus the extra marks number at most \(4N/R+o(N)\) for fixed \(R\), and \(R\) is arbitrary.

Delete all edges incident to a mark, all irregular edges, and the \(o(N)\) edges at block boundaries. Their total count is \(B\le 2M_N+o(N)\). The deleted edges form at most \(M_N+o(N)\) runs since each marked vertex contributes at most one interval of edges. Splitting these at the irregular edges adds only \(o(N)\) runs, so their total cost is at most \(B+M_N+o(N)\) by the arbitrary regular-run estimate and the bound on irregular costs. On every undeleted edge the disjoint supports have size at least two each and lie in a common four-prime set, so each has exactly two primes and the supports are complementary. Hence they alternate on each remaining run, with every even numerator divisible by 4. By (1),
\[
 \rho N+o(N)\le (N-B)/2+4(M_N+1)+B+M_N+o(N)
              \le N/2+6M_N+o(N).
\]
This proves the first assertion.

For the local statement let \(W_{N,L}\) count the \(L\)-edge windows using at least five numerator primes. Ignore windows containing irregular edges or two vertices in some common \(\mathcal A_p\). There are \(o(N)\) of them for fixed \(L\), of total cost \(o(N)\). In a remaining window using at most four primes, at most four extra marks occur, so the same count bounds its cost by \(L/2+6\cdot4+4=L/2+28\). Every other remaining window costs at most \(L+1\). Summing costs, all edges except the bounded endpoint strips are counted \(L\) times, and the omitted endpoint contributions cost \(o(N)\). It follows that
\[
           \liminf W_{N,L}/N\ \ge\
                \frac{(\rho-1/2)L-28}{L/2-27}>0
                         \qquad (L\ge256).
\]

## 2. A five-prime infinite local trajectory and ordinary rational prefixes

**Theorem.** There is one sequence of positive integer numerators \(a_i\asymp i+1\) with prime support contained in \(\{2,5,11,13,47\}\), and one cancellation word \(g_i\in\{1,3\}\), with the following properties.

* They satisfy \(0<g_i a_{i+1}<2a_i\), with \(g_i a_{i+1}/a_i\to2\).
* There is a single profinite \(b_0\) giving integral local trajectories for these data simultaneously at all primes, with oddness, reduction, and the full prescribed cancellation at each step.
* For each \(N\), infinitely many ordinary positive proper reduced fractions \(a_0/b_0\) realize the **same** first \(N\) edges under the actual odd greedy algorithm. Uniformly over those realizations, \(P_{N,N}=c_0 N+o(N)\).

The rational starts may depend on \(N\). No ordinary integer starting denominator realizing the entire infinite sequence is asserted. In particular this construction gives no counterexample. It precludes a positive uniform improvement of the limiting purity constant over *finite prefixes* even with these numerator restrictions, and shows why an argument using local feasibility alone faces a barrier.

### The numerator and cancellation pattern

For \(j,h\ge0\) let
\[
 X_j=a_{2j}=2^{r_j}5^{m_j}47^{n_j},\qquad
 Y_j=a_{2j+1}=11^{u_j}13^{w_j},\qquad
 r_{2h}=6,\quad r_{2h+1}=1 .
\]
Require all the remaining exponents to be at least three, with \(m_j+n_j\equiv j\pmod2\). Set
\[
 (g_{4h},g_{4h+1},g_{4h+2},g_{4h+3})=(1,3,3^{\sigma_h},3),
 \qquad \sigma_h\in\{0,1\}.
\]
For \(j\ge1\), let \(s_j=(v_{2j-1}+v_{2j})\bmod 2\) and require
\[
 u_j-u_{j-1}\equiv1+s_j,\qquad w_j-w_{j-1}\equiv s_j\pmod2.     \tag{5}
\]
Then \(Y_j/Y_{j-1}\equiv 3\) if \(s_j=0\), and \(5\) if \(s_j=1\), modulo 8. When \(j\) is even and positive, \(s_j=1\). We add one compatible constraint modulo 32 below.

All such data satisfy the odd-prime square tests
\[
 \begin{array}{ll}
 -g_{2j-1}g_{2j}Y_{j-1}Y_j\ \text{is a nonzero square modulo }5,47 & (j\ge1),\\
 -g_{2j}g_{2j+1}X_jX_{j+1}\ \text{is a nonzero square modulo }11,13 & (j\ge0).
 \end{array}                                                    \tag{6}
\]
The first line reduces, up to squares, to \(-11\) or \(-39\). Their residues are \(4,1\) modulo 5 and \(36,8\) modulo 47, respectively. For the second line the Legendre symbols are
\[
 \begin{array}{c|rrrrr}
          &-1&2&3&5&47\\\hline
 11&-1&-1&1&1&1\\
 13&1&-1&1&-1&-1
 \end{array}
\]
and both \(r_j+r_{j+1}\) and \(m_j+n_j+m_{j+1}+n_{j+1}\) are odd.

### The extra condition at 2

For each \(i=4h+2\), write
\[
 a_i=2m,\quad a_{i-1}=A,\quad a_{i+1}=C,\quad
 a_{i+2}\equiv0\pmod{64},\quad a_{i+3}=F,
 \qquad (g_{i-1},g_i,g_{i+1},g_{i+2})=(t,v,w,x)=(3,3^{\sigma_h},3,1).
\]
All letters \(m,A,C,F,t,v,w,x\) here are odd. Choose the unique residue \(d\bmod16\) satisfying
\[
                 (tm)^2+tA(2m d-vC)\equiv4\pmod{32}.             \tag{7}
\]
The coefficient of \(d\) is twice an odd number, and \(tvAC\equiv-1\pmod4\) by (5), so the residue exists and is odd. Put
\[
 B\equiv 2m d^2/v-Cd\pmod{16},\qquad
                        F\equiv-B^2/(Cwx)\pmod{32}.              \tag{8}
\]
Here and below division in a congruence is by a unit unless a common factor has explicitly been removed. \(B\) is odd, and its square modulo 32 is well defined. The condition for \(F\) gives \(F/C\equiv-1/3\equiv5\pmod8\), as required by (5). Once the parities of \(u_{2h+2},w_{2h+2}\) are fixed, this lift modulo 32 is attainable because \(11^2\equiv25\bmod32\) generates the four units congruent to 1 modulo 8. Thus the exponents can be fixed in some residue classes modulo 8 and then arbitrarily increased by multiples of 8. This additional rule involves no later sign \(\sigma_{h+1}\).

### Heights and existence of the integer word

Within any fixed pair of exponent classes modulo 8, the allowed logarithms of \(p^u q^w\) with \(p,q\) distinct primes and \(u,w\ge3\) approach every sufficiently large real target from strictly below with error tending to zero. In fact \(8\log p/(8\log q)\) is irrational, so for any tolerance one can use finitely many allowed \(u\) whose logarithmic residues modulo \(8\log q\) meet every open arc of that length. For large enough target one can then take \(w\ge3\) in its prescribed class. This works uniformly over the finitely many pairs of classes, primes here and fixed factors \(2,64\).

Choose a large real \(L\), start with \(\log X_0\) just below \(L\), and take
\[
 \sigma_h=0 \quad\text{if }\log X_{2h}\le L+\log(h+1),
 \qquad \sigma_h=1\quad\text{otherwise}.
\]
In each four-edge block select the largest permitted next numerator strictly below \(2a_i/g_i\) subject to the indicated constraints. The initial \(Y_0\) has no residue constraint. The condition (8) on the next \(Y_{2h+2}\) is already determined when the end of the current block is reached. Thus one always selects in a nonempty union of exponent classes. Write \(\epsilon_i=\log(2a_i/(g_i a_{i+1}))\). Above a fixed threshold of log targets each \(\epsilon_i\) lies between zero and \(1/100\). The change in \(\log X_{2h}\) over the block is
\[
           4\log2-(2+\sigma_h)\log3-\sum_{i=4h}^{4h+3}\epsilon_i .
\]
For \(\sigma_h=0\) this is between \(1/2\) and 1, and for \(\sigma_h=1\) between \(-1\) and \(-1/2\). In particular \(\log X_{2h}\ge L-1\) by induction. Taking \(L\) sufficiently large keeps every intermediate target above the threshold since each of the four steps loses at most 1 in log height. The moving level \(L+\log(h+1)\) has increments tending to zero, so the difference between \(\log X_{2h}\) and the level remains bounded. Indeed after the level increments fall below \(1/2\) the difference moves toward zero whenever it does not cross zero, with bounded overshoot. This proves \(a_i\asymp i+1\) and \(\epsilon_i\to0\). Summation yields
\[
 \#\{i<N:g_i=3\}\log3
   =N\log2+\log(a_0/a_N)-\sum_{i<N}\epsilon_i
   =N\log2+o(N).                                                 \tag{9}
\]

### Solving at the four odd support primes

Fix \(p\in\{5,47,11,13\}\) and seek unit \(b_i,d_i\in\mathbb Z_p\). Work backwards two steps at a time. If \(p\mid a_i\) then \(p\mid a_{i+2}\) and \(p\nmid a_{i+1}\). Begin with any
\[
                         b_{i+2}\equiv-g_{i+2}a_{i+3}\pmod p .
\]
First solve
\[
 b_{i+1}(b_{i+1}+g_{i+1}a_{i+2})=a_{i+1}g_{i+1}b_{i+2}.        \tag{10}
\]
Modulo \(p\) the right side is a nonzero square by (6) at middle \(i+2\). Either nonzero root lifts because the derivative is a unit. Hence \(b_{i+1}\) and \(d_{i+1}=(b_{i+1}+g_{i+1}a_{i+2})/a_{i+1}\) are units. Now solve
\[
                 a_i d_i^2/g_i-a_{i+1}d_i=b_{i+1}.              \tag{11}
\]
Modulo \(p\) this is linear with unit coefficient and nonzero right side, hence gives a unit solution by lifting. Set \(b_i=a_i d_i-g_i a_{i+1}\). It has the required residue \(-g_i a_{i+1}\bmod p\) to continue backwards. Equations (10) and (11) ensure both step identities. If \(p=11,13\), the backward pairs end at \(i=1\). For the final step to 0, use (10) with indices shifted to \(0,1\), valid by the square test at middle 1. Each simple-root lift here and below follows by solving a linear congruence for the next base-\(p\) digit.

### Solving at 2

Use \(i=4h+2\) and (7), (8). Suppose an arbitrary \(b_{i+2}\equiv-xF\pmod{64}\) has been given. In (10) complete the square to get
\[
 (b_{i+1}+w a_{i+2}/2)^2
          =(w a_{i+2}/2)^2+C w b_{i+2}\equiv B^2\pmod{32}.
\]
There is a root \(b_{i+1}\equiv B\bmod16\). Indeed any odd square root modulo \(2^\ell\) with \(\ell\ge3\) can be corrected by adding 0 or \(2^{\ell-1}\) to solve modulo \(2^{\ell+1}\), retaining the root modulo \(2^{\ell-1}\). Also \(w a_{i+2}/2\equiv0\bmod32\). Thus \(b_{i+1}\) and \(d_{i+1}\) are odd. Equation (11) has odd derivative and has the solution \(d\bmod16\) by (8), so it gives an odd \(d_i\equiv d\bmod16\). Set \(b_i=2m d_i-vC\). By (7) we can now solve
\[
                    (b_{i-1}+tm)^2=(tm)^2+tA b_i
                                     \equiv4\pmod{32}.
\]
Divide the right side by 4 to obtain an odd unit congruent to 1 modulo 8 and lift its square root as above. The original root is even, so \(b_{i-1}\) is odd, as is \(d_{i-1}=(b_{i-1}+2tm)/A\). Finally solve (11) at \(i-2\) with odd derivative, giving odd \(d_{i-2}\), and set \(b_{i-2}=a_{i-2}d_{i-2}-g_{i-2}A\). It satisfies \(b_{i-2}\equiv-g_{i-2}A\pmod{64}\), ready to continue. Hence there are arbitrarily long backward solutions through index 0 with every \(b_k,d_k\) odd.

### Simultaneous realization and the purity count

At each of the five support primes \(p\), the finite backward solutions give a single infinite local trajectory by compactness. Precisely, the constraints on the first \(N\) edges form nested nonempty closed subsets of \((\mathbb Z_p^\times)^{\mathbb N}\times(\mathbb Z_p^\times)^{\mathbb N}\) in the variables \(b_i,d_i\). They are nonempty because we can begin the backward lifts arbitrarily far past \(N\). At \(p=3\), choose \(b_0\equiv9\pmod{27}\). Since all \(a_i\) are units here, forward recursion
\[
                  d_i=(b_i+g_i a_{i+1})/a_i,\qquad
                  b_{i+1}=b_i d_i/g_i
\]
gives \(v_3(b_i)=2,\ v_3(d_i)=v_i\) at every step by induction. At every other prime all \(a_i,g_i\) are units, so *any* integral \(b_0\) gives integral coordinates forever. For example one can take \(b_0=1\) at every such prime. The resulting profinite initial value has all its coordinates nonzero. At every prime the output numerator is coprime to the output denominator, so \(g_i\) is the full common factor of \(a_i d_i-b_i\) and \(b_i d_i\), in the sense of local valuations.

For a given horizon \(N\), the \(b_i,d_i\) through that horizon are rational polynomials in \(b_0\). Unit conditions at the five support primes are open, so finite congruences at those primes, together with \(b_0\equiv9\bmod27\), suffice. By the Chinese remainder theorem there are arbitrarily large ordinary integer \(b_0>2a_0\) satisfying them. There is no constraint at any other prime. Each rational \(b_i,d_i\) is integral at all primes and therefore an integer. Oddness and reduction hold by construction. Positivity follows inductively from the forward recursion. The inequalities \(0<d_i-b_i/a_i<2\) make \(d_i\) the first odd integer above \(b_i/a_i\). Writing \(z_i=b_i/a_i\), the recursion gives \(z_{i+1}=z_i d_i/(d_i-z_i)>d_i\) since \(z_0>2\), inductively. Thus the choices are fresh and these are genuine odd greedy prefixes.

For \(N\ge3\), each \(g_i=3\) forces \(3\mid d_i\), and each \(g_i=1\) has \(3\nmid d_i\) for the constructed starts. More generally for any ordinary realization of the same numerator and cancellation word, if \(3\mid d_i\) at \(g_i=1\) then \(3\nmid b_i\) by reduction and \(3\mid b_{i+1}\), and 3 never disappears thereafter. This costs at most one extra impure choice. Each prime \(p\ne3\) can divide at most one \(d_i\) since it then persists in every later denominator, and any shared prime of \(b_j,d_j\) must divide \(g_j\). Therefore
\[
             0\le\#\{i<N:g_i=1\}-P_{N,N}\le\pi(N).
\]
Together with (9) and \(\pi(N)=o(N)\) this proves the claimed saturation uniformly for the finite realizations.

The distinction still to resolve is between an infinite coherent family of local coordinates and one positive integer lying in the intersection of all the finite congruence sets. That issue remains even when the numerators have only five possible prime divisors.

The [arithmetic check](experiments/r3_extremal.py) enumerates the 64 sign cases in (4) and 2,048 compatible dyadic residue cases for (7)–(8). It also constructs an ordinary start for two full blocks by finite lifting and CRT and independently computes the eight greedy steps and their exact cancellations. This example illustrates the simultaneous lift. The proof of existence for every prefix is the argument above.

## 3. A return below the cube root for rises at most three

**Unconditional theorem.** Assume only that the numerators are unbounded and the rises are eventually at most three. Put \(H_i=\max_{0\le k\le i}a_k\). Then
\[
                         \boxed{\liminf_{i\to\infty}
                               \frac{a_i}{H_i^{1/3}}=0.}          \tag{10}
\]
In fact there are times \(t\to\infty\), \(a_t\to\infty\), and \(j>t\) such that
\[
 a_j=o(a_t^{1/3}),\qquad
 \max_{t<k\le j}a_k \le a_{t+1}+o(a_t^{1/3}),\qquad
 a_{t+1}=O(a_t^{1/3}).                                          \tag{11}
\]
Consequently an eventual lower bound \(a_i\ge c H_i^{1/3}\) for **any** \(c>0\) implies boundedness under the rise cap. The use of the running maximum matters. The small ratio in (10) need not be attained in one jump.

We first establish a recurrence result at the critical exponent, then remove its cancellation hypothesis to prove (10)–(11).

**Theorem.** On a positive fresh tail with rises at most three and \(g_i\le C a_i^{2/3}\), suppose the numerators are unbounded. Then infinitely many distinct primes \(q\) each satisfy
\[
       q\mid d_i\quad\text{infinitely often},\qquad
       q^2\mid g_i\quad\text{infinitely often}.
\]
Thus if only finitely many primes recur squared in the cancellations, boundedness holds for **every** fixed \(C\) at the critical exponent.

In fact write \(P_i=P^+(d_i)\) for the largest prime factor and \(u_i=d_i/P_i\). Put \(D=C^{3/2}\) with \(C\ge1\). There exist fixed odd integers \(r_1,r_2,\ldots>1\), pairwise coprime, with every prime factor above \(4D\), such that for every \(L\) there are arbitrarily high excursions with
\[
                 (u_{n+j},g_{n+j})=(r_j,1),\qquad 1\le j\le L.
                                                                    \tag{12}
\]
All primes of the first \(L\) integers simultaneously persist in the denominator for arbitrarily many further steps. Each fixed prime in this infinite word is repeatedly introduced from outside the denominator and repeatedly erased. The dependence on \(C\) is allowed in the word.

The point is to work forward from the **last prime label** before a forced loss. A lower bound on the number of consecutive composites alone would allow all their prime factors to drift to infinity.

### A high interval before a forced loss

Use the two pairs chosen in [R2_RATCHET, §7](R2_RATCHET.md#7-forced-runs-of-composite-choices-at-the-critical-exponent). For clarity, the input to the argument is a sequence of pairs of losses \(t_1,t_2\), with primes \(p_1,p_2\) and \(B_r=p_r^3\), such that
\[
 \begin{gathered}
 p_1\to\infty,\qquad p_2/p_1\to\infty,\qquad \log p_2=O(\log p_1),\\
 \max_{j\le t_r}a_j<B_r,\qquad a_{t_r}\ge B_r/D,\qquad
 p_r^2\mid g_{t_r},\qquad p_r\mid d_{t_r}.
 \end{gathered}
\]
These use only the two prime pairs at bounded distance on a high excursion and the short obstruction at their first losses. All prime labels, prices and losses here refer to the original tail.

Put \(\eta=1/(2D)\). Let \(s_r\) start the final stretch of heights at least \(\eta B_r\) ending at \(t_r\), so \(a_{s_r}\le\eta B_r+3\). Its length \(t_r-s_r\) is \(\gg_C B_r\). These stretches are disjoint since \(\eta B_2>B_1\). At most one label through \(t_2\) has a 3-power above \(2B_2\), since that power would persist and a second such label would force a cancellation above the height bound. Choose a stretch with none, and write \(B,p,s,t\) for its parameters. For \(s\le i<t\) one has
\[
 g_i<4D,\qquad g_i>1\ \Longrightarrow\
                          a_i-a_{i+1}>a_i/3\ge\eta B/3 .
\]
Thus there are \(O_C(1+(t-s)/B)\) steps with \(g_i>1\), by the bound of three on rises and the total height range.

There is a prime label in \([s,t)\). In detail, the [uniform estimate (6)](repo-latest/docs/THEORY_REPORT.md#31-a-uniform-estimate-independent-of-how-late-the-horizon-is) with horizon \(t\) and cutoff \(2B\) gives only \(O(\pi(2B)+\log B)=o(B)\) exceptional indices. Every nonexceptional composite has a prime factor at most \(2B\). A factor above \(4D\) cannot occur twice in \([s,t)\) since it persists and no cancellation there can contain it. The finitely many primes at most \(4D\) occur at most once each in any uninterrupted stretch with \(g_i=1\), and there are only \(O_C(1+(t-s)/B)\) such stretches and exceptional cancellation steps. Altogether \(o(t-s)\) of the labels in this interval are composite. Take \(j\) to be the last prime label index there.

### A bounded sequence of cofactors from the left end

For each fixed integer \(k\ge0\) we claim, for all large members of the chosen sequence,
\[
             t-j>k,\qquad
             u_{j+k}\le(2D^2)^{2^k-1}.                            \tag{13}
\]
At \(k=0\) this is immediate. Suppose (13) is known at \(k\), and set \(i=j+k+1\le t\), \(z=P_{i-1}\). We have \(\log z\sim\log d_{i-1}\gg\log B_2\), by the fixed cofactor bound, \(i\gg_C B\) from the rise restriction, and \(\log d_n\sim\kappa 2^n\). All exact powers in \(d_i\) with prime base above \(2B_2\) together have log mass
\[
                              (2+o(1))\log z .
\]
Indeed the smaller-prime part costs \(O(\log B_2)\) by [R2_RATCHET, Theorem 2](R2_RATCHET.md#3-the-logarithmic-size-of-the-entire-small-prime-part) away from 3, and by the selection of this stretch at 3. The large powers and \(z\) persist in \(b_{i+1}\) and their prime bases are distinct. Here \(a_{i+1}\le B+3\), and \(z\) has exponent one in \(d_{i-1}\) by the fixed cofactor bound.


Some such base in \(d_i\) must exceed \(z\). To see this, the ordered inequalities [(3) in R2_RATCHET](R2_RATCHET.md#sublinear-cancellation) hold for these powers and \(z\) without any removals, say at \(\lambda=7/4\). A conflicting pair, of lesser price \(V\ge(2B_2)^2\), would require a loss with \(g\ge V\) below height \(B+3+3V^{(\lambda+1)/2}\), impossible since that height must be at least \(V^{3/2}/D\). Thus the bases increase in price order. If \(z\) were last then the second inequality of (3) would imply
\(\log z\ge(\lambda-1)(2+o(1))\log z\), a contradiction.

Consequently \(P_i>z\), and the short obstruction at the cut \(i+1\) applied to \(z,P_i\) gives \(P_i\ge z^2/D\). This uses \(a_{i+1}<z\) and the bound on \(g\). Since \(s\le i-1<t\), we have \(g_{i-1}a_i/a_{i-1}\ge\eta\). The choice recurrence gives
\[
     u_i=\frac{d_i}{P_i}<\frac{D}{\eta}u_{i-1}^2
                              =2D^2u_{i-1}^2 .
\]
If \(i=t\) then \(p\mid d_t\) and \(P_t>z>p\), contradicting the resulting fixed bound for \(u_i\). This proves (13).

### An infinite word and recurring prime squares

For each fixed \(k\ge1\), both \(u_{j+k}\) and \(g_{j+k}\) take only finitely many values and \(u_{j+k}>1\) by definition of the last prime. Passing to a diagonal subsequence, fix the pair at every position in the limit, with each fixed initial block eventually exact. Among the first \(K\) positions the number of nonunit cancellations is at most \(3(B+3K)/(\eta B)\) by the drop bound above. For each fixed \(K\), let \(B\to\infty\). Thus the entire limiting word has only finitely many such cancellations. After their final occurrence every prime occurs in at most one cofactor, since each finite block is realized with \(g=1\). Drop a further finite initial segment to remove all occurrences of primes at most \(4D\). The resulting cofactors are the \(r_j\) of (12).

Every \(q\mid r_j\) is absent from the input denominator at each realization of that position, since \(g=1\), and enters the output denominator. From there it persists through \(b_t\) since \(g_i<4D\) before \(t\). It also persists through \(b_{t+1}\), since \(p^2\mid g_t,\ g_t/p^2\le C\) and for each fixed block \(p\to\infty\) while all its primes are fixed. The remaining number of steps tends to infinity by (13). Between successive reintroductions of \(q\), it must disappear at least once, and any disappearance costs a multiple of \(q^2\) in the cancellation. The reintroductions occur arbitrarily late, proving the theorem.

As a further restriction, for a fixed \(q\mid r_1\) the [single-prime gain bound](CROSSING.md#2-a-prime-cannot-persist-through-arbitrary-gain) gives \(\max_{n+2\le i\le t+1}a_i<a_{n+2}+B_q\), with \(B_q\) independent of the excursion. The time to the loss tends to infinity while the possible net height gain from the first cofactor stays bounded.

### A second collapse under critical cancellation

There is a stronger conclusion under the critical hypothesis. Along the same selected sequence of losses \(t\), the numerators subsequently return to at most \(O(a_t^{8/27})\) before gaining more than \(O(a_t^{8/27})\) above \(a_{t+1}\). Thus in this case the improvement from (10) is a full power saving.

To see this, the proof of (13) gives
\[
                 u_i< K u_{i-1}^2,\qquad K=2D^2,
\]
on \([j+1,t]\) whenever \(u_{i-1}\le p\). Indeed the only use of a fixed bound for \(u_{i-1}\) in the proof was \(\log P_{i-1}\sim\log d_{i-1}\) and simplicity of this prime in \(d_{i-1}\). Both still hold uniformly since \(\log p\ll\log B_2=o(\log d_{i-1})\). If the cofactors never reached \(p\) by \(t\), the same proof would give \(P_t>P_{t-1}>p\), impossible since \(p\mid d_t\).

Starting at \(u_j=1\), record the first crossing of each of four levels
\[
           M_1=p^{1/36},\qquad M_{k+1}=2K M_k^2
                                  \quad (k=1,2,3).
\]
At the crossing the cofactor is in \([M_k,K M_k^2)\), so all four crossings are distinct. They occur strictly before \(t\), since \(K M_4^2=O_C(p^{4/9})<p\) for large \(p\), and even at a crossing at \(t\) the preceding argument would force \(u_t\ge p\).

In each cofactor retain only the exact prime powers exceeding \(4D\). The discarded part is bounded in terms of \(C\) only. Each retained power \(q^e\) persists through \(b_t\), since it exceeds every intervening \(g_i\). In detail its valuation in the choice exceeds that in the cancellation, so the full exponent passes to the new denominator. A first decrease would cost a multiple of \(q^{e+1}\), impossible. Two retained powers cannot share a base since both would exceed the cancellation at the second occurrence. They also persist through \(b_{t+1}\) since \(q<p\) and \(g_t/p^2\le C\). Drop the entire group containing a power of 3 if there is one.

Track the remaining powers in \(b_{t+1}\), reducing a tracked exponent only when the physical exponent falls below it. Every base is at least 5 and at most \(Y=K M_4^2\). As long as there are at least two bases, the [shifted two-prime obstruction](R2_RATCHET.md#1-what-one-close-pair-gives) forces a first tracked decrease from the current height \(A\) at some input below \(A+3Y^2\). If \(R\) is the product of the powers lost in this update, the cancellation is divisible by \(R^2\) by the valuation law. Hence the new height is bounded by
\[
                  A'< 2(A+3Y^2)/R^2\le (A+3Y^2)R^{-3/2},
\]
since \(R\ge5\). Iterate until at most one base remains. This takes finitely many updates because tracked exponents decrease. The product of all \(R\)'s is \(\gg_C M_1M_2\gg_C p^{1/12}\). Indeed, except for the group dropped at 3 and the group containing the possible final base, at least two entire groups have been removed.

The gain terms \(3Y^2\) sum geometrically after multiplication by the subsequent factors, since each factor is at most \(5^{-3/2}\). Thus the final height is
\[
               O_C\big(p^{1-3/(2\cdot12)}+Y^2\big)
                    = O_C(p^{8/9})=O_C(a_t^{8/27}).
\]
Moreover every intermediate height, including those between updates, is at most \(a_{t+1}+O_C(Y^2)\). This argument needs no upper bound on the time to the successive decreases.

### Removal of the cancellation hypothesis

If \(g_i/a_i^{2/3}\) is unbounded, take a subsequence \(t\) on which this ratio tends to infinity. Since \(g_t<a_t\), also \(a_t\to\infty\), and
\[
                  a_{t+1}<2a_t/g_t=o(a_t^{1/3}).
\]
This gives (11) with \(j=t+1\).

Otherwise take \(C\) as in the recurrence theorem. At the selected losses, \(a_t\ge p^3/D\), \(g_t\ge p^2\), and hence
\[
                           a_{t+1}<2p\le 2D^{1/3} a_t^{1/3}.
\]
For successive \(m\), choose a prime \(q_m\mid r_m\), so \(q_m\to\infty\) by pairwise coprimality. Take an increasing sequence of loss times \(t=t(m)\) for which \(q_m\mid b_{t+1}\) and \(p>m B_{q_m}\). This diagonal choice is possible since for each **fixed** \(m\) the prime persists through arbitrarily high losses, and the gain bound \(B_{q_m}\) depends only on \(q_m\).

Unboundedness guarantees a first crossing of \(a_{t+1}+B_{q_m}\) after \(t+1\). By the [single-prime crossing theorem](CROSSING.md#2-a-prime-cannot-persist-through-arbitrary-gain), on or before that crossing some step \(h\ge t+1\) costs \(g_h\ge q_m^2\). All inputs from \(t+1\) through \(h\) are strictly below \(a_{t+1}+B_{q_m}\). The output at \(j=h+1\) satisfies
\[
           a_j<\frac{2(a_{t+1}+B_{q_m})}{q_m^2}=o(p).
\]
Since \(B_{q_m}=o(p)\), this gives (11). Finally \(H_j\ge a_t\), proving (10) in both cases.

The proof permits arbitrarily deep returns. It does not exclude an unbounded trajectory with rises at most three or establish a one-step little-oh estimate at the critical exponent.


