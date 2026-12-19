# The exact separation threshold for excluding a square maximum

Let \(r=1.44448470044\ldots\) be the positive root of \(8r^3-16r-1=0\). All three conclusions of [the sparse radical theorem](R2_RADICAL.md) hold for the enlarged range
\[
 \boxed{\quad \frac23\le\alpha<\frac{2}{1+r}=0.8181683442879\ldots .\quad}
\]
The improvement over the rational cutoff there is small. Its significance is that this is the **exact threshold for simplicity in the limiting power lists** satisfying the separation inequalities of that report. The array in [§4](R2_RADICAL.md#4-a-limiting-array-with-a-square) has a square at equality. The question of boundedness for integer trajectories is separate and remains open.

The proof uses [two finite integer certificates](experiments/r2_cubic.py) and an iteration in which the total remaining mass of certain later labels would grow without bound. There is no external radical hypothesis. The [endpoint argument](R2_ENDPOINT.md) recovers the sparse radical assertion even at equality by tracking finite errors across scales.

## 1. Lists and their order

Use [§§1–2 of the radical report](R2_RADICAL.md#1-power-lists-at-a-common-height). Fix \(r<\lambda<\beta=2/\alpha-1\). For the limiting full line or left-infinite half-line, each time \(j\) has total mass \(2^j\). A power of exponent \(e\) has base log \(y\) and mass \(M=ey\). Arranged in increasing order, the entries satisfy
\[
 y_s\ge\frac{(\lambda+1)M_t+(\lambda-1)y_t}{2}\quad(t<s),\qquad
 (\lambda-1)\sum_{t<s}M_t\le y_s.                              \tag{1}
\]
Both inequalities hold on any sublist. In particular base logs are separated by a factor at least \(\lambda\) and the ordering coincides with mass order.

For the finite tests we weaken (1) to
\[
 L=\frac{144448}{100000}<r,\qquad
 m=2(1-1/L),\qquad m_2=\frac{4(L-1)}{2L-1}.
\]
The proof of [the signed-label rule](R2_RADICAL.md#2-excluding-square-maxima-by-a-finite-computation) still applies. Indeed the script checks \(3(L-1)>1,\ m_2>m>1/2,\ (3L+1)m_2/4\ge Lm,\ (3L+1)Lm/2>2,\ (2+L)m>2\). It follows that the maximum \(w_j\) through time \(j\) belongs to that time and is simple or square. Its mass is at least \(m2^j\), or \(m_2 2^j\) for a square. Every nonmaximum is simple. No entry strictly between \(w_j\) and \(w_{j+1}\) belongs to time \(j+1\).

Suppose a square maximum exists, and translate and rescale to put that maximum at time 1. Work from now on with the collection of all entries at times \(0,-1,-2,\ldots\). Its mass is 2 and its maximum is below the time-1 square, whose base log is at most 1.

## 2. The two forced prefixes

Put
\[
 Z=2/\lambda^2,\qquad h=16(1-Z).
\]
Always list entries in **decreasing** mass order. For a list starting at time \(j\) divide all masses and base logs by \(2^j\). Label time \(j+1-k\) by \(k\ge1\), negating the first appearance of \(k\) precisely when its maximum is a square.

**Initial prefix.** Starting at time 0, the first eight labels must be
\[
                     (1,2,1,3,4,5,3,6).                         \tag{2}
\]
All entries displayed here are simple. The first two masses are at most \(1/\lambda\) and \(1/\lambda^2=Z/2\) by comparison to the time-1 square and then to each other. The sixth mass is at most \(1/16\), so the eighth is at most \(1/(16\lambda^2)=Z/32\).

**Induction prefix.** At time \(j\le0\), keep all entries from times at most \(j\). Also include every entry from times \(j+1,\ldots,0\) strictly below \(w_j\). Give each such additional entry the label 0. All are simple, since maxima increase strictly with time. Write
\[
 z=w_j/2^j,\qquad
 R=2^{-j}\sum_{\substack{\text{entries at times }j+1,\ldots,0\\ M<w_j}}M .
\]
Assume \(w_j\) simple, \(z\le Z\) and \(R\ge h\). Then the first seven labels in the combined list must be
\[
                     (1,0,2,3,4,2,5).                           \tag{3}
\]

Here is the verification of (2)–(3). Use \(U=144448,\ V=100000\) in the integer rows [(3) of the radical report](R2_RADICAL.md#2-excluding-square-maxima-by-a-finite-computation). Each new nonzero label follows the same extension rule. If the largest absolute label seen is \(k\), the next legal nonzero symbols are \(1,\ldots,k-1,k+1,-(k+1)\). The induction test permits 0 at every extension. A zero does not change \(k\).

* In the initial test the first label is \(1\) or \(-1\). Use the original rows with \(y_{-1}=1\).
* In the induction test the first label is \(1\), with initial row \(y_0\le95854/100000\). This upper bound exceeds \(2/L^2\). Use the adjacent separation rows from the second position onwards, and the ordinary list total and maximum rows only for the nonzero labels.
* For a displayed induction prefix with base logs \(y_l\), masses \(M_l=e_l y_l\), and length \(n\), the unseen-tail rows are
  \[
   \begin{aligned}
    (L-1)\left(2-\sum_{\substack{l<n\\ \mathrm{label}_l\ne0}}M_l\right)&\le y_{n-1},\\
    (L-1)\left(2+\frac{66347}{100000}-\sum_{l<n}M_l\right)&\le y_{n-1}.
   \end{aligned}
  \]
  Indeed the first row counts only the remaining full lists. The second counts the whole remaining mass, with \(R\) replaced by a lower bound since \(R\ge h>16(1-2/L^2)>66347/100000\). The last displayed entry is larger than every remaining entry, so (1) applies to both sums.

All displayed base logs are in \([0,1]\). The tests stop exploring a prefix as soon as it has the required initial symbols. Every other prefix is extended in all allowed ways unless a nonnegative integer combination of the rows gives \(A\cdot y\le b\) with \(\sum_l\min(A_l,0)>b\). These inequalities contradict the unit box. Row normalizations and the floating-point linear program only propose multipliers. Every elimination is verified on the original integer rows after clearing denominators. The exact checks gave the following counts.

| Test | Depth | Integer refutations | Unmatched survivors by depth |
|---|---:|---:|---|
| Initial | 17 | 479 | 1, 1, 1, 1, 1, 2, 3, 5, 5, 6, 5, 5, 11, 8, 7, 4, 0 |
| Induction | 16 | 274 | 1, 1, 2, 3, 5, 5, 3, 3, 4, 3, 3, 3, 3, 4, 1, 0 |

## 3. Growth of the remaining mass

By (2), \(j=-5\) satisfies the induction hypotheses. The eighth entry is the simple maximum there with \(z\le Z\). The second label, belonging to time \(-1\), has appeared just once by then. All its remaining mass lies below this maximum. It contributes at least \(32(1/2-Z/2)=h\) to \(R\).

Now apply (3) at such a time \(j\). The fifth entry has normalized mass at most \(1/8\), so the seventh is at most \(1/(8\lambda^2)\). This seventh entry is the simple maximum at \(j-4\). At the new scale \(z'\le16/(8\lambda^2)=Z\). The only displayed zero is the second entry, of normalized mass at most \(z/\lambda\le Z/\lambda\). All other zero entries lie below the new maximum. So do all remaining entries of the old first label, totaling \(1-z\) in the old normalization. The two sets are disjoint. Thus at the new scale
\[
 R'\ge16(R-Z/\lambda+1-Z)=16(R-Z/\lambda)+h .
\]
The cubic gives
\[
 h-Z/\lambda=16-32/\lambda^2-2/\lambda^3>0 .
\]
Consequently \(R'-R\ge16(h-Z/\lambda)>0\). The same hypotheses recur four indices earlier, with a fixed positive increment at each repetition. But (1) at the current maximum bounds \(R\le z/(\lambda-1)\le1/(\lambda-1)\) at every scale. This contradiction excludes a square maximum. Combined with the nonmaximum argument, it proves simplicity of all positive entries.

An additional marked power in a full-line limit is also simple, since it lies in a gap between consecutive maxima and (1) applies there. Thus [the scale localization and sparse counting proof](R2_RADICAL.md#3-localizing-a-repeated-prime-at-its-own-scale) applies unchanged throughout the asserted range.

**Formal scope.** [R2Cubic.lean](proofs/R2Cubic.lean) proves the growth contradiction and equality of the three normalized parameters from the displayed block inequalities, in theorems `finite_growth`, `no_blocks`, and `rigidity`. Deriving those hypotheses, including the signed-prefix certificates and the passage to limiting lists, remains a paper proof with an exact finite calculation.

## 4. Rigidity at equality

At \(\lambda=r\), every full-mass array satisfying (1) has at most one repeated entry. If there is one, normalize its time to 1. The square itself and **all lists at earlier times** then agree exactly with [the array at equality](R2_RADICAL.md#4-a-limiting-array-with-a-square).

Indeed, the nonmaximum exclusion and the two finite prefix tests use only \(L<r\), so they apply at equality as well. With \(Z=2/r^2\) and \(h=16(1-Z)=Z/r\), the recurrence becomes
\[
                   R'-h\ge16(R-h).
\]
The uniform upper bound on \(R\) forces \(R=h\) at every stage, starting at \(j=-5\). At every application of (3), equality in the lower bound for \(R'\) now forces \(z=Z\), the displayed zero to have mass \(Z/r=h\), and labels 2, 3, 4 to have no undisplayed mass. The seventh entry has mass \(Z/16\) since the next stage has \(z'=Z\). Thus the fifth entry attains its upper bound \(1/8\) and the two intervening ratios are exactly \(r\). The seven consecutive normalized masses are therefore
\[
 Z,\quad h,\quad X/2,\quad 1/4,\quad 1/8,\quad 1/(8r),\quad Z/16,
 \qquad X=1-1/(4r).
\]
Here the third and sixth entries exhaust the mass \(1/2\) of label 2. The fourth entry is all of label 3. The only remaining mass from the old first label is \(1-Z\), giving the unique zero entry at the next stage after rescaling by 16.

In the initial prefix (2), the relation \(R=h\) at time \(-5\) forces the second entry to be \(Z/2\) and leaves no remainder from labels 1, 3, 4, 5. The first must be \(1/r\), by separation from this second entry and from the time-1 square. Thus the square has base log 1 and occupies all of time 1. The eighth entry has mass \(Z/32\), forcing the sixth and seventh to be \(1/16\) and \(1/(16r)\). The remaining list totals determine all other initial entries. Together with the iterated blocks this proves the claim about earlier lists. Any later repeated entry would force this one to be simple by exactly the same argument, a contradiction.

This last rigidity conclusion concerns limiting arrays. It does not by itself control repeated entries on scales whose ratios diverge along a sequence of finite trajectories.
