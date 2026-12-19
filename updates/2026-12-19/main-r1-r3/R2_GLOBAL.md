# The eight-step return and the primes of its pair differences

**Open.** I found no integer in the infinite tree and no exclusion of all integers. The arguments below give new necessary conditions on a single integer survivor. They use all its shifted iterates, without a Fourier estimate. The main results in §§2–6 are elementary apart from the prime number theorem in the asymptotic for prime lags. They do not assume abc.

## 1. Which tests are independent?

Use cyclic subscripts on \(A=(8,11,16,13,16,11,8,13)\), put \(L=8,\ D=2^L,\ S=\{2,11,13\}\), and suppose \(b_0>16\) is an integer surviving the word forever. Write
\[
 f_i(X)=X(X+A_{i+1})/A_i,\quad b_{i+1}=f_i(b_i)=b_i d_i,\quad
 F_h=f_{h+L-1}\circ\cdots\circ f_h,\quad x_j=b_{Lj}.
\]
Set \(H_i=\log b_i,\ h_n=\log x_n\). The denominators increase and
\(H_i=\kappa 2^i+O(1)\) for some \(\kappa>0\). Indeed \(H_{i+1}-2H_i\) is bounded and is at least \(-\log16\). Summing with weights \(2^{-i-1}\) gives \(\kappa\ge H_0-\log16>0\). All constants below can depend on \(b_0\).

Requiring \(x_0,\ldots,x_J\) each to survive \(N\ge1\) periods is precisely survival for \(N+J\) periods from \(x_0\). The intervals of tested steps overlap or touch. This equivalence uses exact inputs, or enough local precision for the full time interval, because the maps divide by elements of \(S\). Testing the graph \(y=F_0(x)\) at the same finite modulus on all coordinates thus needs extra input digits. Requiring all the positive coordinates to be \(\le Y\) amounts to \(x_J\le Y\). Neither observation gives independent copies of the starting density.

Instead, write
\[
 V_N=\prod_{0\le m<n\le N}(x_n-x_m),\qquad
 \Lambda_N=\operatorname{lcm}_{0\le m<n\le N}(x_n-x_m).
\]
The following consequences would all have to hold for the same survivor.

* At least \(2N^2-O(N)\) distinct primes \(p>N\) divide \(V_N\) and never divide any \(b_i\) or \(d_i\), even later in the orbit. Each has an explicitly specified first repetition and lag at some power of \(p\).
* For prime lags alone, at least \((4-o(1))N^2/\log N\) distinct such primes have the prescribed eventual period already modulo \(p\). Entry into the cycle modulo \(p\) may precede entry modulo \(p^e\).
* The log lcm is \((N+C_{256})h_N+O(16^N)\), with the explicit constant of §6. Its prime powers have an asymptotically geometric distribution of multiplicities among the pair differences, weighted as in §6.
* For each \(\epsilon>0\), at only \(O_\epsilon(1+\log^*N)\) terminal indices \(n\le N\) can even one \(x_n-x_m\), \(m<n\), have \(S\)-part \(\ge x_n^\epsilon\).

These are restrictions on the differences. They do not conflict with the pairwise coprimality of the choices \(d_i\) or their known factorizations. The count of primes in the first bullet is far smaller than the log lcm can accommodate.

## 2. The primes at which the maps divide

For a fixed terminal raw step \(j=i+Lr\), \(i\ge0,\ r\ge1\), put
\[
 \delta_{i,r}=b_j-b_i,\qquad \eta_{i,r}=b_j+b_i+A_{i+1}.
\]
For any prime \(p\), separately for \(\delta\) and \(\eta\), one has
\[
 \sum_{1\le r\le j/L}v_p(\eta_{j-Lr,r})\log p\ll H_j,
 \qquad
 \sum_{1\le r\le j/L}v_p(\delta_{j-Lr,r})\log p\ll H_j.            \tag{1}
\]
The largest summand is at most \(\log(3 b_j)\). If \(k\ge2\) terms have valuation at least \(e\), their earlier \(b_i\)'s agree modulo \(p^e\), since \(A_{i+1}\) is constant. The second smallest of those integers is at most \(b_{j-L(k-1)}\). Taking its difference from the smallest bounds the \(k\)-th largest summand by \(H_{j-L(k-1)}\). Sum the geometric series. In particular all three primes of \(S\) together cost \(O(H_j)\) at this terminal step.

There is also a time separation stronger than (1). For \(p\in S\), set \(E_p=10,2,2\), respectively in the order \(2,11,13\). Write \(\nu_n(d)=v_p(x_{n+d}-x_n)\) for \(d\ge1\). There are fixed thresholds \(M_2=16,\ M_{11}=M_{13}=3\) such that
\[
 \nu_n(d)\ge M_p\quad\Longrightarrow\quad \nu_{n+1}(d)=\nu_n(d)-E_p.       \tag{2}
\]
Indeed at each raw step
\(A_i\delta_{i+1,r}=\delta_{i,r}\eta_{i,r}\).
At 2, starting with 16 bits of agreement keeps at least two bits throughout the eight steps because the total denominator loss is 14. At even phases the secant is odd, at odd phases it is \(2\bmod4\), giving four bits back. At the odd primes three digits keep at least one digit throughout. All eight derivative numerators \(2b_i+A_{i+1}\) are units on the infinite word, by the regular branch tests of [the local calculation](repo-latest/docs/THEORY_REPORT.md#6-exact-local-inverse-trees-and-periodicity). The critical class 10 at phase 6 for 11 fails at the next block. Thus the secants are units and two digits are lost. Only the implication (2) is needed. A difference can gain many digits again after it has fallen below threshold.

Here is a transfer argument that allows the next comparison to start at an earlier index. Suppose \(\nu_i(d)=v\ge M=M_p\) at a pair ending at \(j=i+d\), and put \(E=E_p\) and \(t=i+\lfloor(v-M)/E\rfloor\). Then \(M\le\nu_t(d)<M+E\). For every \(k\ge0,\ d'\ge1\) with
\[
 k+d'\le t,\qquad d'\le t-i,
\]
we have
\[
 \nu_k(d')< M+E+E(t-d'+d-k).                                    \tag{3}
\]
Otherwise (2) applied up to \(t-d'+d\) gives agreement to at least \(M+E\) digits between \(x_{t-d'}\) and \(x_t\), and between \(x_{t-d'+d}\) and \(x_{t+d}\). Subtraction gives \(\nu_{t-d'}(d)=\nu_t(d)\), contradicting \(\nu_{t-d'}(d)=\nu_t(d)+Ed'\). This uses the last high comparison of the old shift. It does not require \(k\ge i\), any divisibility between the lags, or any control on how the two runs of agreement began.

If \(v\log p\ge\epsilon h_j\), then \(v\le h_j/\log p\) and \(t-i\gg_\epsilon D^j\) for large \(j\). The right side of (3) is \(O(h_j)\). A second such endpoint \(l=k+d'\) with \(j+C_\epsilon\le l\le t-i\) is therefore impossible for a suitable fixed \(C_\epsilon\). Greedily take the first exceptional endpoint, discard the next \(C_\epsilon\) endpoints, and repeat. The selected endpoints eventually grow at least as \(c_\epsilon D^j\), hence their count through \(N\) is \(O_\epsilon(1+\log^*N)\). For a large \(S\)-part apply this at threshold \(\epsilon/3\) to the three primes and take the union.


## 3. Where a given prime power first gives equality

At \(p\notin S\) the maps are integral over \(\mathbb Z_p\). The sequence of states \((i\bmod L,b_i\bmod p^e)\) is deterministic, with a first periodic state and a minimal period of the form \(Lr\). The second coordinate may repeat at other phases. We always require the phase to agree.

Define \(c_h=-A_{h+1}/2\), and for \(r\ge1\) let
\[
 U_{p,r}=\max_{0\le h<L}v_p(F_h^r(c_h)-c_h).
\]
All terms are finite and nonnegative. Indeed normalization by the current numerator changes the maps to
\[
 z\longmapsto z+(A_i/A_{i+1})z^2,
\]
which never decrease a real input and strictly increase a nonzero one. In particular the negative real critical points cannot be periodic. Also
\[
 \sum_{p\notin S}U_{p,r}\log p\ll D^r.                           \tag{4}
\]
For a rational \(u/v\) in lowest terms each raw step at most squares \(\max(|u|,v)\) times a bounded constant. Hence each of the \(L\) rational differences in (4) has numerator of log size \(O(D^r)\).

Fix a lag \(r\) and \(p\notin S\). The valuations \(v_p(\delta_{i,r})\) never decrease, and their increment at \(i\) is exactly \(v_p(\eta_{i,r})\). They and the increment cannot both exceed \(U=U_{p,r}\) at the same \(i\). Otherwise \(2b_i+A_{i+1}=\eta_{i,r}-\delta_{i,r}\) vanishes modulo \(p^{U+1}\), so \(b_i\equiv c_i\) there. Applying \(F_i^r\) contradicts the definition of \(U\). Thus there is **at most one** \(i\) for this \(p,r\) with \(v_p(\eta_{i,r})>U\). After such a jump the difference already has valuation \(>U\).

For each pair \(i,r\), retain the prime powers \(q=p^e\) satisfying
\[
 p\notin S,\quad U_{p,r}<e\le v_p(\eta_{i,r}),\qquad
 q\nmid\delta_{i+1,s}\quad(s\mid r,\ 1\le s<r).                   \tag{5}
\]
Then \(q\mid\delta_{i+1,r}\) and \(q\nmid\delta_{i,r}\). The period at \(i+1\) divides \(Lr\), has to be a multiple of \(L\), and cannot be a proper such divisor by (5). The state at \(i\) is not periodic since otherwise it would have the same period and \(q\mid\delta_{i,r}\). Therefore at this power the first periodic state is **exactly** \(i+1\), of period **exactly** \(Lr\). At phase-zero returns, the preperiod is \(\lfloor i/L\rfloor+1\), and the period is \(r\). In particular if \(i+Lr<LN\) then \(q\mid V_N\). This establishes first entry separately at each retained power. It does not assert the same entry at the prime.

Let \(W_{i,r}\) be the sum of \(\log p\) over the retained powers, with one term for each exponent \(e\). Then
\[
 \sum_{r=1}^{\lfloor j/L\rfloor}
 \left(\log\eta_{j-Lr,r}-W_{j-Lr,r}\right)\ll H_j.               \tag{6}
\]
The primes in \(S\) cost \(O(H_j)\) by (1). Exponents at most \(U\) cost \(O(\sum_{r\le j/L}D^r)=O(H_j)\) by (4). A proper divisor \(s\) in (5) costs at most \(\log\delta_{i+1,s}\). For \(r>1\) the sum over those divisors is
\[
 \ll 2^i\sum_{s\le r/2}D^s\ll H_jD^{-r/2}.
\]
Summing over \(r\) proves (6). Since \(\eta_{i,r}\ge b_j\), at each \(j\) only \(O_\epsilon(1)\) pairs can have \(W_{i,r}<(1-\epsilon)H_j\).

## 4. Counting distinct primes across powers and lags

Two deterministic facts distinguish what can change when the modulus rises.

1. If some raw derivative vanishes on the eventual cycle modulo \(p\), then the period at every \(p^e\) is the same as modulo \(p\). One turn starting in a residue ball of the cycle contracts differences by at least one digit. At every finite depth the return on that ball has a unique periodic point, since sufficiently many turns map the entire ball to a singleton. Reduction also forces the period at \(p^e\) to be a multiple of the original period.
2. If no such derivative vanishes, each raw step on the cycle preserves distances inside the corresponding residue ball by the secant identity. At finite depth it gives a bijection onto the next ball. Every point over a cycle state is already periodic. Thus the first periodic raw index is the same at all powers, and the periods at nested powers divide one another by reduction.

In the first case any two retained powers for this prime have the same lag, so by §3 they belong to the same row \(i\). In the second case they must again be in the same row, and their lags must be comparable by divisibility. Define \(R_i=N-1-\lfloor i/L\rfloor\), and use just the pairs
\[
 0\le i<LN,\qquad R_i/2<r\le R_i.
\]
There are \(L\sum_{R=0}^{N-1}\lceil R/2\rceil=2N^2+O(N)\) such pairs. The lags in each row are pairwise incomparable. Taking \(\epsilon=1/2\) in (6) loses only \(O(N)\) pairs across all terminal indices \(j<LN\). Distinct remaining pairs have disjoint supporting prime sets. We can discard lags 1 and primes \(\le N\) at cost \(O(N)\).

None of these \(p>N\) can ever divide any \(b_i\), nor any \(d_i\). Otherwise the eventual cycle modulo \(p\) would be zero, of full-return period 1. On \(p\mathbb Z_p\) each full return is tangent to the identity modulo \(p\), since \(F_h'(0)=1\). For a periodic residue modulo \(p^a\) in this ball, the return through its period acts by translation on the next digit. The next period is either unchanged or multiplied by \(p\). All full-return periods at powers would therefore be powers of \(p\), incompatible with \(1<r\le N\). This proves the first count in §1.

## 5. Prime lags and genuine periods modulo the prime

Use all pairs with \(i+Lr<LN\) and \(r\) prime, which again have incomparable lags within each row. The number is
\[
 L\sum_{r<N,\ r\ {\rm prime}}(N-r)=(4+o(1))N^2/\log N
\]
by the prime number theorem. By (6) and §4 select one distinct supporting prime \(p>N\) for each pair except \(O(N)\) exceptions. If its full-return period modulo the prime is smaller than \(r\), it is 1. The fixed residue is nonzero by §4. At some first lift of its fixed-point period the period becomes \(r\). The corresponding next digit is acted on by an affine map \(w\mapsto \lambda w+c\) over \(\mathbb F_p\) with \(\lambda=F_0'(x)\) at the fixed residue \(x\). This follows by expanding the integral polynomial at the fixed lift, modulo one more digit. A nontrivial orbit of prime length \(r<p\) forces \(\lambda\) to have order \(r\). Indeed \(\lambda=0\) gives only a fixed cycle, \(\lambda=1\) gives lengths 1 or \(p\), and otherwise one can translate the fixed point to zero.

Only \(O(r/\log N)\) primes \(p>N\) can do this for a given \(r\). Here is a proof which also checks for potential zero resultants. For a nonzero complex periodic point of a normalized return, the successive points \(z_i\) are all nonreal because a real periodic point must be zero. Each normalized step \(T_i(z)=z+a_i z^2,\ a_i=A_i/A_{i+1}>0\), satisfies
\[
 |T_i'(z_i)|^2=(1+2a_i\Re z_i)^2+(2a_i\Im z_i)^2
 >
 \left|\frac{\Im z_{i+1}}{\Im z_i}\right|^2.
\]
Multiplication round the cycle proves that every nonzero periodic multiplier has modulus greater than one. At zero the return has expansion \(X+cX^2+\cdots\) with \(c>0\), so \(P(X)=(F_0(X)-X)/X^2\) is nonzero at zero. Clear fixed denominators in \(P\) and in \((F_0')^r-1\), using only primes in \(S\). Their integer resultant is nonzero by the multiplier estimate, and has log absolute value \(O(r)\). Indeed use the product formula over the fixed roots of \(P\), the fixed leading coefficient to a power \(O(r)\), and fixed denominators to powers \(O(r)\). Every proposed bad \(p\) divides it, yielding the bound.

Summing these losses over the prime lags costs \(O(N^2/\log^2 N)\), proving the second assertion of §1. In this assertion the **period** is exact at the prime, while the first periodic state is still specified at the retained power. In the contracting case the two levels need not have the same first periodic state.


## 6. The size of the lcm and how often its prime powers recur

For \(q=p^e\) let \(C_N(q)\) count the pairs \(0\le m<n\le N\) with \(q\mid x_n-x_m\). Define
\[
 T_{N,k}=\sum_{p^e:\ C_N(p^e)\ge k}\log p,\qquad
 t_k(d)=\min\{t\ge d:\ \sum_{\ell\ge1}(t-\ell d+1)_+\ge k\}.
\]
For example \(T_{N,1}=\log\Lambda_N,\ t_1(d)=d\). We claim a uniform finite formula with \(\mu\) the Möbius function. For all \(k\ge1\), with \(m_d=N-t_k(d)\),
\[
 T_{N,k}=\sum_{d:\ t_k(d)\le N}\sum_{s\mid d}\mu(d/s)
             \log(x_{m_d+s}-x_{m_d})+O(N^2\log(2N)).                \tag{7}
\]
Even at primes where the maps divide, the error is only polynomial in \(N\).

### 6.1. Closing the congruences under forward shifts

For a fixed prime \(p\), put \(c_p=v_p(\prod_{h=0}^{L-1} A_h)\). At each exponent \(e\ge1\) take the equivalence relation \(x_m\equiv x_n\bmod p^e\) on \(\{0,\ldots,N\}\), and let \(R_e\) be the least equivalence containing it that respects forward shifts. This means \(m\,R_e\, n\) with \(m,n<N\) implies \(m+1\,R_e\, n+1\). These relations are nested as \(e\) increases. One can construct \(R_e\) by repeatedly merging two classes whenever the implication fails.

For \(m<n\) put \(v_{mn}=v_p(x_n-x_m)\) and let \(w_{mn}\) be the largest \(e\) with \(m\,R_e\, n\), or zero if none. Then
\[
 v_{mn}\le w_{mn}\le v_{mn}+Nc_p .
\]
Indeed \(v_{m+1,n+1}\ge v_{mn}-c_p\) by the raw secant identity, without any regularity requirement. Consider the \(N+1\) successive drops in precision from \(e\) to \(e-(N+1)c_p\), truncating at zero. At least one drop from \(a\) to \(\max(0,a-c_p)\) leaves the partition into congruence classes unchanged, since the number of classes lies between 1 and \(N+1\) and cannot increase. Hence at that \(a\) the **true congruences** are already closed under forward shifts. This partition contains all \(R_e\)-matches by minimality, and \(a\ge e-Nc_p\). In particular \(w=v\) off \(S\).

For each \(e\), if any pair is \(R_e\)-equivalent, let \(u+d_0\) be the earliest repeated index and \(u\) its unique earlier match. The sequence of classes then follows a cycle of length \(d_0\) from \(u\) through index \(N\), by the forward implication and distinctness of earlier classes. Thus \(m\,R_e\, (m+s)\) for \(s>0\) in range exactly when \(m\ge u\) and \(d_0\mid s\). This uses the first entry and period at **this exponent**, both of which may depend on \(e\).

Consequently the number of equivalent pairs is \(\sum_{\ell\ge1}(N-u-\ell d_0+1)_+\). For each \(d\) in (7), the sum of \(\mu(d/s)\) over \(s\mid d\) with \(m_d\,R_e\,(m_d+s)\) is 1 if \(d=d_0,\ m_d\ge u\), and zero otherwise by Möbius inversion. Summing over \(d\) therefore gives the indicator of at least \(k\) equivalent pairs. If the classes are all distinct, both sides vanish. Now sum over \(e\). This proves (7) exactly at the level of \(w\), since \(w_{mn}\) counts the exponents giving a match. Replacing \(w\) by \(v\) changes the left side at prime \(p\) by at most \(Nc_p\log p\), since the number of eligible exponents is the \(k\)-th largest pair valuation, or zero if there are fewer than \(k\) pairs. On the right the cost per summand has the same bound. There are at most \(\sum_{s\le N}\lfloor N/s\rfloor\) summands and only \(p\in S\) can introduce error. This proves (7).

### 6.2. A second term in the lcm

Each log difference in (7) equals \(h_ND^{m_d+s-N}+O(1)\) uniformly, since \(x_{n-1}/x_n\to0\) and \(h_n=\kappa D^n+O(1)\). For \(k=1\) the diagonal \(s=d\) contributes \(N h_N\). The off-diagonal coefficient extends to the absolutely convergent sum
\[
 C_D=\sum_{d\ge2}\sum_{s\mid d,\ s<d}\mu(d/s)D^{s-d}
    =\sum_{q=2}^\infty\frac{\mu(q)}{D^{q-1}-1}.
\]
Indeed \(q=d/s\) and the inner tail for fixed \(d\) is bounded by \(\sum_{1\le s\le d/2}D^{s-d}\ll D^{-d/2}\). Hence
\[
 \log\Lambda_N=(N+C_D)h_N+O(D^{N/2}),\qquad
 \log V_N=\left(\frac{D}{D-1}N-\frac D{(D-1)^2}\right) h_N+O(N^2).    \tag{8}
\]
The second formula sums \(n h_n+O(n)\) over terminal indices \(1\le n\le N\). For the lcm, the finite version of (7) with \(h_N D^{s-d}\) in place of each log difference retains the smaller \(O(N^2\log(2N))\) error.

For fixed \(k\), one has \(t_k(d)=d+k-1\) whenever \(d\ge k\), since only the first lag is needed. Thus (7) gives \(T_{N,k}=D^{1-k}N h_N+O_k(h_N)\), and subtracting the analogous result for \(k+1\) gives
\[
 \sum_{p^e:\ C_N(p^e)=k}\log p=(1-D^{-1})D^{1-k}N h_N+O_k(h_N).      \tag{8a}
\]
This distinguishes recurrence of the same power at several pairs from recurrence of the underlying prime at a different power. It gives no unconditional log radical equivalent.


## 7. Ordinary primes with odd multiplicity for individual pairs

One can force actual prime divisibility for **every** pair in two ranges, without the averaging of (6). We require a prime \(p\notin S\) with the first periodic raw state modulo \(p\) at \(i+1\), period \(Lr\), and with \(v_p(\eta_{i,r})\) odd. We exclude the eventual zero cycle. Let \(B_{i,r}\) be the product of these distinct primes.

For each \(0<\epsilon<1/5\), uniformly as \(i\to\infty\),
\[
 1\le r\le (1/5-\epsilon)\log_D i
 \quad\Longrightarrow\quad
 \log B_{i,r}\gg i D^{-4r}.                                    \tag{9}
\]
In the other direction, as \(r\) tends to infinity through primes,
\[
 2^i=o(r)\quad\Longrightarrow\quad \log B_{i,r}\gg r.             \tag{10}
\]
Odd valuation can be greater than one. The conclusions are unconditional applications of [Bérczes, Evertse and Győry, Theorem 2.2](https://arxiv.org/pdf/1301.7168#page=4). In the notation of [the previous power estimates](POWERS.md), let \(\operatorname{sf}(m)\) be the positive product of the primes occurring to odd multiplicity in a nonzero integer \(m\). For an integral polynomial \(G\) of degree \(q\ge3\) without repeated roots and \(X>1\) integral with \(G(X)\ne0\), the cited bound over \(\mathbb Q\) at the infinite place gives
\[
 \log\log X\le 212 q^4\log(4q)+50q^4\max\{\log\operatorname{sf}(G(X)),\log\|G\|_\infty\}.       \tag{11}
\]
Here \(\|G\|_\infty\) is the largest absolute coefficient. Apply the theorem to \(G(X)=\pm\operatorname{sf}(G(X))Y^2\).

### 7.1. The polynomial recording a reflected return

At phase \(h=i\bmod L\), abbreviate \(A_{h+1}=a,\ F_h=F\) and put
\[
 R_r(X)=F^r(X)+X+a=(F^r-\mathrm{id})(-a-X).
\]
The second expression holds by reflection in the first quadratic. In particular \(R_r(b_i)=\eta_{i,r}\). It has a **double** root at \(-a\), since the coefficient of \(X^2\) in \(F^r(X)-X\) is positive. Every other root is simple by §5. Clear denominators by \(C_0=1,\ C_{t+1}=A_{h+t}C_t^2\). Then \(C_{Lr}R_r\) is monic integral by direct composition. Let \(G_r\) be the monic polynomial whose roots reflect the nonzero periodic points of \(F\) of exact period \(r\) by \(y\mapsto-a-y\). These are algebraic integers and the root set is Galois invariant. Therefore \(G_r\) is integral and
\[
 C_{Lr}R_r(X)=(X+a)^2\prod_{s\mid r}G_s(X).
\]
The degree of \(G_1\) is \(D-2\), and for \(r>1\) the degree lies between \(D^r-\sum_{s\le r/2} D^s\) and \(D^r\). The coefficients satisfy \(\log\|G_r\|_\infty\ll D^r\). Indeed if any point on a raw periodic orbit has modulus \(>40\), every succeeding raw step increases the modulus by a factor at least \(3/2\), impossible. All roots of \(G_r\) thus have bounded modulus.

There is a set of bad primes of total log weight \(O(D^r)\), independent of \(b_i\), outside which each \(p\mid G_r(b_i)\) has the required nonzero cycle and first entry already modulo \(p\), and \(v_p(\eta_{i,r})=v_p(G_r(b_i))\). First discard \(S\) and the primes in the numerators of \(G_r(-a/2)\) and \(G_r(-a)\). Both values are nonzero and have log numerator \(O(D^r)\). This excludes a simultaneous zero of \(\delta_{i,r},\eta_{i,r}\), and excludes entry into zero. For \(r>1\) discard in addition all common-root primes of \(G_r,R_s\) for proper \(s\mid r\), meaning common roots after reduction. Indeed if the period at \(i+1\) divides \(Ls\), then \(b_{i+Ls}\equiv b_{i+Lr}\pmod p\), forcing \(p\mid R_s(b_i)\). The factorization now also gives the equality of valuations.

For completeness the common-root primes have a much smaller cost than a generic determinant estimate. For \(s\mid r,\ s<r\) the polynomial \(R_r/R_s\) is divisible by \(G_r\) over \(\mathbb Z[S^{-1}]\). At every root \(\alpha\) of \(R_s\) its value is
\[
 \sum_{\ell=0}^{r/s-1}\lambda^\ell,\qquad
 \lambda=(F^s)'(-a-\alpha).
\]
Indeed the successive differences of the iterates of \(F^s\) telescope, and after dividing by \(F^s(Y)-Y\) the \(\ell\)-th quotient at a fixed point of \(F^s\) is the derivative of \(F^{s\ell}\) there. This also treats the double root at \(-a\). These sums are nonzero by §5 and by \(\lambda=1\) at zero. Write \(P=\prod_{h=0}^{L-1}A_h\). Each intermediate periodic point is an algebraic integer since the same monic clearing works for every phase. Thus \(P^s\lambda\) is an algebraic integer by the raw derivative product. The product over all \(D^s\) roots \(\alpha\), counted with multiplicity, of
\(P^r\sum_{\ell=0}^{r/s-1}\lambda^\ell\)
is a nonzero rational integer by Galois invariance. Its log absolute value is \(O(rD^s)\) by the uniform bound on the complex orbit. Each common-root prime outside \(S\) divides this integer. In a splitting field with a place above \(p\), the monic cleared \(R_s\) splits into integral linear factors, so a common root lifts to some \(\alpha\) for which the quotient reduces to zero. Summing over proper \(s\mid r\) costs \(O(rD^{r/2})=O(D^r)\), as claimed.

Now use (11) at \(G_r(b_i)\). The left side is \(i\log 2+O(1)\). The degree and coefficient terms, and the loss from all bad primes after multiplication by \(50q^4\), cost \(O(D^{5r})=o(i)\) in the range of (9). This proves (9).

### 7.2. A short polynomial for large prime lags

Put \(j=i+Lr\). Apply (11) to the monic cleared quartic associated to
\[
 (f_{j-1}\circ f_{j-2})(X)+b_i+A_{i+1}
\]
at \(X=b_{j-2}\). Its value is \(\eta_{i,r}\) times a fixed factor supported on \(S\). Its log coefficient bound is \(O(1+2^i)\). It is squarefree because no critical value of a composition of these raw maps is an integer. Indeed at a critical step \(t\) the image is \(-A_{t+1}^2/(4A_t)\), of negative valuation at each prime dividing \(A_t\). Such a valuation remains negative at every later step. This uses \(\gcd(A_t,A_{t+1})=1\). The left side of (11) is \((i+Lr-2)\log 2+O(1)\), forcing log odd-prime product \(\gg r\) if \(2^i=o(r)\). Discard \(S\) and the primes of
\[
 (2b_i+A_{i+1})(b_i+A_{i+1})\delta_{i+1,1}.
\]
Their total log weight is \(O(2^i)=o(r)\). Exactly as in §7.1 this excludes earlier entry and the zero cycle. Since \(r\) is prime, period 1 of the full return is the only smaller possibility and has been excluded by the last factor. This proves (10).

### 7.3. A fixed lag with full weight, counting exponents

For each fixed \(r\), the sum of \(v_p(\eta_{i,r})\log p\) over the good ordinary primes from §7.1, **without** the oddness requirement, equals
\[
 (\deg G_r) H_i+o(H_i)\qquad(i\longrightarrow\infty).
\]
Indeed within each phase, take a splitting field of \(G_r\). Each root \(\alpha\) is nonperiodic for \(F_h\). It maps to the image of the corresponding periodic point \(y=-a-\alpha\). If \(\alpha\) were also periodic it would be the same predecessor on that cycle, forcing \(y=-a/2\), impossible. In particular \(\alpha\) is nonexceptional, since a point with a finite backward orbit must be periodic. The phase orbit of \(b_h\) wanders by strict growth. Apply [Hsia and Silverman, Theorem 11](https://msp.org/pjm/2011/249-2/pjm-v249-n2-p04-p.pdf#page=14) at the finite places above the fixed bad primes, with target each root \(\alpha\). The local proximity sum is \(o(H_i)\), as the canonical height differs by \(O(1)\) from the usual height. Since the root and input are integral at these places, these local sums account for the discarded valuations of the monic \(G_r(b_i)\). The latter has log absolute value \((\deg G_r)H_i+o(1)\). This argument does not give uniformity as \(r\) grows.


## 8. Conditional radical law and the remaining gap

The following implication uses an additional hypothesis, the exact moving-form inequality used in [the repository's moving-divisor argument](repo-latest/docs/THEORY_REPORT_R2.md#3-a-use-of-moving-divisors-that-survives-changing-symbols). For every fixed \(d\ge2,\epsilon>0\), assume uniformly for primitive squarefree integral polynomials \(G\) of degree \(d\) and integral \(X>1\) with \(G(X)\ne0\) that
\[
 (d-1-\epsilon)\log X
 \le \log\operatorname{rad}|G(X)|+O_{d,\epsilon}(1+\log\|G\|_\infty).          \tag{12}
\]
This is the specialization with infinity as an extra mark. We use (12) as a hypothesis only. The original preprint linked in that report was unavailable for independent verification here.

Under (12),
\[
 \log\operatorname{rad}V_N\sim N h_N,\qquad
 \frac{\log\operatorname{rad}V_N}{\log V_N}\longrightarrow\frac{255}{256}.       \tag{13}
\]
To see this, generalize §7.2 to the last \(k\) steps for fixed \(k\) and \(j=i+Lr\), using \(Lr\ge k\). The cleared polynomial is monic and squarefree by the same critical-value argument, of degree \(d=2^k\), with log coefficient bound \(O_k(1+H_i)\). Its value at \(b_{j-k}\) is \(\eta_{i,r}\) times a factor supported on \(S\). Since \(dH_{j-k}=H_j+O_k(1)\) and \(H_i/H_j\ll D^{-r}\), first letting \(r\to\infty\) and then \(k\to\infty\) in (12) gives
\[
 \log\operatorname{rad}\eta_{i,r}=(1+o(1))H_j
\]
uniformly in \(i\). Discarding primes with valuation at least two costs at most \(\log\eta_{i,r}-\log\operatorname{rad}\eta_{i,r}=o(H_j)\) from this log radical. Also discard \(S\) and the primes of
\[
 (2b_i+A_{i+1})(b_i+A_{i+1})\prod_{s\mid r,\ s<r}\delta_{i+1,s}.
\]
This costs \(O(H_jD^{-r/2})\) by §3. The remaining primes have exact first raw periodic state \(i+1\) and period \(Lr\) modulo the prime. Hence different pairs \(i,r\) give disjoint sets. Summing over \(i+Lr<LN\) gives the lower bound in (13) since
\[
 \sum_{j<LN}\lfloor j/L\rfloor H_j=N h_N+O(h_N),
\]
and any fixed finite list of lags costs \(O(h_N)\). The upper bound is (8) since \(\operatorname{rad}V_N\mid\Lambda_N\). Under the same hypothesis (8a) holds with the left side restricted to \(e=1\) and error \(o_k(Nh_N)\), as the total weight for \(e>1\) is \(o(Nh_N)\).

In particular, even such a strong radical assumption is compatible at the level of these estimates with all necessary repetitions of prime powers. None of these results bounds the signed sum at zero in [the previous intersection analysis](INTERSECTION.md) or proves that an integer trajectory with the stipulated prime divisors is impossible.

## 9. What is mechanically checked

[The Lean file](proofs/R2Global.lean) proves four components against the upstream import.

* The theorem **repelling** proves the complex derivative bound of §5 for arbitrary nonempty finite lists of normalized quadratic steps with positive coefficients.
* The theorem **transfer** proves (3) from (2) and the equivalence between a valuation threshold and a congruence of the two endpoints.
* The theorem **high_jump** proves the threshold crossing and uniqueness of §3 given the valuation increment identity and the bound on simultaneous divisibility.
* The theorem **closure_precision** proves the existence of a precision \(a\in[\max(0,e-Nc_p),e]\) at which true congruences respect forward shifts, assuming at most \(c_p\) digits of loss per step. This gives the bound in §6.1 by minimality.

The global counts, analytic estimates, and the verification of the hypotheses of the three arithmetic lemmas are paper arguments. [The finite check](experiments/r2_global.py) tests the regularity used in (2) by local enumeration. It also checks the prime-power statements on modular polynomial orbits for eight seeds, primes through 401 outside \(S\), exponents through 3 and 12 periods. For example from seed 23955 modulo \(173\) the phase states are periodic from raw step 0, whereas modulo \(173^2\) they first enter the cycle at raw step 1. Both periods are \(8\cdot5\). The script also checks all thresholds in the finite Möbius formula on 31 local data sets, including the first four periods of the known seed 11928032086596799197 at the three primes of \(S\). These modular tests do not presume an integer survivor.

