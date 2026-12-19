# A polynomial bound for repeated factors outside a sparse set

**Sharp extension.** [The cubic argument](R2_CUBIC.md) replaces the rational cutoff below by \(2/(1+r)=0.8181683442879\ldots\), where \(8r^3-16r-1=0\) and \(r>1\). It uses the power lists and localization proof here. The separate rational certificate in §2 gives an independent check just inside that range.

Use the notation and hypothesis of [the prime-power product theorem](R2_RATCHET.md). The positive fresh tail has unbounded \(a_i\), rises at most three,
\(D_i=\log d_i\sim\kappa 2^i\), \(H_i=\max_{j\le i+1}a_j\), and
\[
 g_i\le C a_i^\alpha,\qquad
 \frac23\le\alpha<\frac{200000}{244449}=0.8181665705\ldots .
\]
Here \(\beta=2/\alpha-1>\lambda=144449/100000\). Write \(\operatorname{rad}d\) for the product of the distinct primes dividing \(d\). Put
\[
 R_i=\frac{d_i}{\operatorname{rad}d_i}\,3^{-(v_3(d_i)-1)_+}.
\]

**Theorem.** For some fixed \(C_1\) the following hold.

1. Among all \(i\le N\), at most \(O(1)\) have \(d_i/\operatorname{rad}d_i> H_N^{C_1}\).
2. With the individual cutoff, \(R_i\le H_i^{C_1}\) outside \(O(1+\log^* N)\) indices through \(N\). Including 3, \(d_i/\operatorname{rad}d_i\le H_i^{C_1}\) outside \(O(1+\log\log(3H_N))\) indices.
3. For every \(\epsilon>0\), outside \(O_\epsilon(1+\log^*N)\) indices through \(N\),
\[
 \log\operatorname{rad}d_i\ge(1-\epsilon)D_i,\qquad
 \log P^+(d_i)\ge\big(2(1-1/\beta)-\epsilon\big)D_i,\qquad
 v_{P^+(d_i)}(d_i)=1 .
\]

Part 3 extends the [previous \(40/49\) result](RAT_CHANGES.md#4-a-larger-range-for-the-sparse-radical-estimate). Parts 1 and 2 also control repeated powers too small to be visible in the normalized list of their own label. The proof uses elementary growth and prime-power estimates plus an [exact integer certificate](experiments/r2_radical.py). There is no abc or moving-form hypothesis. As throughout this discussion, these are necessary consequences **under unboundedness**, not a boundedness theorem.

## 1. Power lists at a common height

By [Theorem 2](R2_RATCHET.md#3-the-logarithmic-size-of-the-entire-small-prime-part), for \(Y\ge5\),
\[
 \sum_{5\le p\le Y}v_p(d_i)\log p\ \ll\ \log\max(Y,H_i).          \tag{1}
\]
In particular every prime \(p>H_i,\ p\ge5\) has exponent bounded by an absolute constant for this trajectory, say \(E\), by setting \(Y=p\).

At any horizon \(i\), record from all \(d_j,\ j\le i\), the exact powers with base \(p>H_i\). They occur at different primes, are absent from the initial denominator and persist unchanged through \(b_{i+1}\). Indeed \(g_t<a_t\le H_i\) throughout. For an entry write \(y=\log p,\ M=e y\) where \(e\) is its exponent, and order by \(M+y\). For all sufficiently large horizons and entries \(r<s\),
\[
 y_s\ \ge\ \frac{(\lambda+1)M_r+(\lambda-1)y_r}{2},\qquad
 (\lambda-1)\sum_{r<s} M_r\le y_s .                            \tag{2}
\]
To see the first bound, at a first loss the price is at least \(\exp(M_r+y_r)\) and the height is below \(H_i+3p_rp_s\le4p_rp_s\), by the shifted barrier. Use the strict inequality \(\lambda<\beta\) to absorb constants. For the second bound put \(\Delta_r=(M_r-y_r)/2\). The increment of \((M+y)/2\) between consecutive entries is at least
\((\lambda-1)M_r+(2-\lambda)\Delta_r+\Delta_s\). Sum and retain the last \(\Delta_s\). In particular \(M_s\ge y_s\ge(1+\lambda)M_r/2>M_r\). Bound (2) holds for every sublist and also with any fixed parameter strictly between 1 and \(\beta\) in place of \(\lambda\).

The limiting lists we use are obtained as follows. Choose a center \(k\le i\) tending to infinity, with \(D_k/\log H_i\to\infty\). Divide \(M,y\) by \(D_k\). At each fixed offset \(j\) for which \(k+j\le i\), put entries from \(d_{k+j}\) in decreasing mass order, pad with zeros, and take simultaneous subsequential limits. The geometric separation controls the tails uniformly, and each positive entry retains its integer exponent by the bound \(E\). The inequalities (2) survive for any finite collection of positive entries and hence for arbitrary sums by monotonicity. If \(v_3(d_{k+j})\log3=o(D_k)\), the list has total mass \(2^j\) by (1). The limiting time domain is a full line or a half-line extending indefinitely to the left. In a full-line limit one can also retain a marked entry from a label whose offset goes to \(+\infty\) if its normalized mass stays in a compact subinterval of \((0,\infty)\). Separation keeps this entry distinct from all the others.

## 2. Excluding square maxima by a finite computation

Assume all lists have full mass \(2^j\) on one of the time domains above. Let \(w_j\) be the largest mass through time \(j\) and \(y_j\) its base log. The total through \(j\) is \(2^{j+1}\), so
\[
 2^{j+1}\le w_j+y_j/(\lambda-1).
\]
Consequently \(w_j\ge m2^j\), \(m=2(1-1/\lambda)>1/2\), and the maximum occurs at time \(j\) itself. Since \(w_j\le2^j\), we have \(y_j\ge(\lambda-1)2^j>2^j/3\). **The exponent is exactly one or two.** For exponent two the sharper bound is \(w_j\ge m_2 2^j\) with \(m_2=4(\lambda-1)/(2\lambda-1)\).

Any entry between \(w_j,w_{j+1}\) has base log at least \(\lambda m 2^j\), by (2) in the simple case and \((3\lambda+1)m_2/4\ge\lambda m\) in the square case. If repeated, it would require
\[
 w_{j+1}\ge (3\lambda+1)\lambda m 2^j/2 > 2^{j+1}.
\]
It cannot come from time \(j+1\) either since \((2+\lambda)m>2\). Thus every nonmaximum is simple. The same gap argument excludes any additional marked repeated entry in a full-line limit, independently of its assigned time.

Suppose a square maximum occurs. Translate and rescale so it occurs at time 1. Its base log is at most 1. List **only** the entries of times \(0,-1,-2,\ldots\) in decreasing mass order. Encode time \(1-k\) by the positive label \(k=1,2,\ldots\), with a minus sign on its first appearance exactly if that maximum is a square. The first symbol is \(1\) or \(-1\). Once the largest absolute label seen is \(k\), the next symbol is among
\[
 1,\ldots,k-1,\quad k+1,\quad -(k+1).
\]
First appearances are ordered by their strictly decreasing maxima, and label \(k\) cannot supply an additional mass in the immediately preceding gap by the previous paragraph.

Let \(y_0,\ldots,y_{n-1}\in[0,1]\) now denote the base logs in a proposed prefix, and let \(e_l=2\) for negative symbols and 1 otherwise. Write \(U=144449,\ V=100000\). The required rows are
\[
 \begin{aligned}
 ((U+V)e_l+U-V)y_l &\le 2V y_{l-1} &&(y_{-1}=1),\\
 2^{k-1}\sum_{l:\,|\mathrm{label}_l|=k}e_l y_l&\le1,\\
 2^{k-1}(V+(U-V)e_f)y_f&\ge2(U-V)
       &&(f=\text{first index of absolute label }k),\\
 (U-V)\Big(2-\sum_{l<n}e_l y_l\Big)&\le V y_{n-1}.
 \end{aligned}                                                 \tag{3}
\]
They follow respectively from adjacent separation, each list's total, the maximum bound, and the unseen tail inequality in (2). The upper boundary \(y_{-1}=1\) relaxes the actual base of the square at time 1.

The [certificate](experiments/r2_radical.py) extends each surviving signed prefix by **all** permitted letters. For a rejection, it takes a nonnegative integer combination of (3) written as \(\le\) inequalities. For the resulting \(A\cdot y\le b\), it checks with integers that \(\sum_l\min(A_l,0)>b\), impossible on the unit box. The floating-point optimizer only proposes multipliers. A missing or invalid proposal retains the prefix. In the verification run 3,341 words were refuted. The survivor counts starting at length 1 were

~~~text
1 1 1 1 1 2 3 6 6 8 11 16 22 15 14 13 14 21 18 12 13 11 18 28 22 4 1 1 1 1 0
~~~

No sequence of length 31 survives. This proves simplicity of all maxima and hence of every positive entry on a full line or left-infinite half-line of full lists.


## 3. Localizing a repeated prime at its own scale

We first prove part 3 of the theorem. At centers \(i\) tending to infinity with \(v_3(d_{i+j})\log3=o(D_i)\) for each fixed \(j\le0\), take \(k=i\) in §1. The required condition on \(H_i\) follows from the rise cap. The half-line lists have full mass. By §2 the positive entries in the central list are simple and exhaust its mass. Any prescribed finite number of positive entries are eventually simple in the approximants, proving \(\log\operatorname{rad}d_i\sim D_i\). The largest one is the actual largest prime for large indices, because its limiting mass is positive, every other recorded mass is strictly separated below it and omitted bases are negligible. In the maximum estimate \(m\), take any separation parameter below \(\beta\) and let it increase to \(\beta\). This proves the asserted largest-prime estimate in the limit.

For fixed tolerance, failure must therefore lie within a bounded number of steps after some \(j\) with \(v_3(d_j)\log3\ge\tau D_j\) for some fixed \(\tau>0\), by diagonal selection. Such \(j\) occur only \(O_\tau(1+\log^*N)\) times by the [one-prime estimate](SOURCE.md#lean-results). Indeed the oversized power persists and forbids another such label while all cancellations are below it. The rise cap forces the next such index to be at least a constant times \(\exp(\tau D_j)\) for large \(j\).

For the stronger conclusions, consider a prime \(p\ge5\) at index \(i\) with \(e=v_p(d_i)\ge2\). Write \(M=e\log p\). There are fixed constants \(A>1\) and \(K>1\) such that
\[
 p>H_i^K\quad\Longrightarrow\quad
 \exists j\le i:\quad M/A\le D_j\le A M,\qquad v_3(d_j)\log3\ge M/A .       \tag{4}
\]
If not, choose failures with \(A,K\to\infty\). We have \(M\to\infty\) and \(M/\log H_i\to\infty\). Let \(k\le i\) be the last index with \(D_k\le M\). Then \(1\le M/D_k\le2+o(1)\), by eventual strict increase and \(M\le D_i\). Pass to a subsequence on which \(i-k\) is fixed or tends to infinity. For every fixed offset in the resulting time domain, \(D_{k+j}\asymp_j M\), so failure of (4) makes the log mass at 3 negligible there. The limiting lists centered at \(k\) have full mass. If \(i-k\) is fixed, the repeated entry survives with positive mass in that list, contradicting §2. If \(i-k\to\infty\), it survives as an additional marked entry of mass in \([1,2]\). The maxima \(w_j\) of the full-line lists tend to zero on the left and to infinity on the right. Hence the marked entry lies strictly in one of their gaps. The same gap calculation in §2 excludes it. This proves (4).

Enlarge \(K\) after fixing \(A\) so that \(K> A^2 E+ A+2\). Assign each occurrence in (4) to one such \(j\). For any fixed \(j\), restrict initially to assignments through a finite horizon, and let \(i_*\) be their latest label. Denote one of the corresponding masses there by \(M_*\). For every assignment to this \(j\),
\[
 \log p\ge M/E\ge M_*/(A^2E)>\log H_{i_*}.
\]
Thus **all** the assigned powers coexist at the last horizon, with distinct bases. Their logs lie in \([D_j/A,A D_j]\), so geometric separation in (2) bounds their number by a constant independent of \(j\) and the horizon. Finitely many initial indices can be absorbed in the constant. Since the assigned \(j\)'s satisfy \(v_3(d_j)\log3\ge D_j/A^2\), they number \(O(1+\log^*N)\) through \(N\). At every other label the repeated factors off 3 are supported below \(H_i^K\), so (1) proves the bound for \(R_i\).

For the individual cutoff at 3, two successive events \(3^{v_3(d_i)}>H_i^K\) at \(i<i'\) require \(H_{i'}>H_i^K\). Otherwise the earlier exponent is preserved and the subsequent choice cannot contain so large a power. More explicitly, if all \(g_t\) through \(i'\) are smaller than the earlier power, the denominator valuation at 3 is unchanged from just after the first event, and any further choice at 3 has valuation at most \(v_3(g_t)\). There are thus \(O(1+\log\log(3H_N))\) such events. To include the assignments off 3 even when \(H_N\) grows slowly, those assigned to \(j\) with \(D_j\le A^2\log H_N\) have \(j=O(1+\log\log(3H_N))\) by dyadic growth, with only \(O(1)\) assignments per \(j\). Every larger assigned \(j\) satisfies \(v_3(d_j)\log3>\log H_N\), which can happen at most once. Combining both counts gives the stated bound.

Finally use the **common** cutoff \(p>H_N^K\) for all \(i\le N\). Every assigned \(j\) now satisfies \(v_3(d_j)\log3\ge M/A>\log H_N\). There can be at most one such \(j\) since \(g_t<H_N\) through the horizon. There are at most a bounded number of assignments to it. All remaining labels satisfy the common polynomial bound by (1), except possibly the one label with \(3^{v_3(d_i)}>H_N\). This proves part 1 and completes the theorem.

## 4. A limiting array with a square

There is a nearby obstruction to further progress using (2) alone. Let \(r\) be the root between \(1.44448\) and \(1.44449\) of
\[
 8r^3-16r-1=0 .
\]
At separation parameter \(r\), put a single square of mass 2, base log 1, at time 1. Put a simple singleton \(2^j\) at every later time \(j\ge2\). For the earlier times set \(A=1/r,\ Z=2/r^2,\ X=1-1/(4r)\). All their entries are simple. The decreasing list begins
\[
 A,\quad Z/2,\quad 1-A,
\]
then continues with the following block, repeated for \(s=0,1,\ldots\),
\[
 16^{-s}\left(X/4,\quad1/8,\quad1/16,\quad(1-X)/4,\quad Z/32,\quad(1-Z)/2\right).
\]
Use time 0 for \(A,1-A\) and time \(-1\) for \(Z/2\). In block \(s\), use times \(-2,-3,-4,-2,-5,-1\), respectively, shifted by \(-4s\). Thus the \(Z\)-terms pair with their complements in the next block, with the initial \(Z/2\) completed in block 0. All lists have the required dyadic totals.

The ratios at the transitions \(A\to Z/2\), \(1/16\to(1-X)/4\), \((1-X)/4\to Z/32\) and \(Z/32\to(1-Z)/2\) equal \(r\), the last by the cubic. All other consecutive ratios among the simple earlier entries exceed \(r\), as checked by rational intervals in the certificate. From \(A\) upwards to the square, (2) holds at equality. From the square to 4 it requires only \(4\ge(3r+1)/2\). The sum inequality follows by telescoping as in §1. This is a countermodel to an inference from the limiting inequalities at \(r\). It is not an integer odd-greedy orbit.

