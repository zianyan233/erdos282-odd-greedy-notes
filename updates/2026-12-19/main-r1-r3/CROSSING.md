# An exponential upper bound for gain with a persistent prime

[Crossing.lean](proofs/Crossing.lean) checks §§1–2 below, including the exact period, its logarithmic bound, and the price in cancellation. [UpstreamSource.lean](proofs/UpstreamSource.lean) applies the result to the actual distinct odd greedy remainder function. Sections 3–4 give additional paper consequences.

## 1. No downward turn at a common multiple

On a positive reduced fresh segment write
\[
 a_i d_i=b_i+g_i a_{i+1},\qquad b_i d_i=g_i b_{i+1},\qquad g_i a_{i+1}<2a_i .
\]
The choices, denominators and cancellations are odd. Adjacent numerators have opposite parity. Suppose only that each rise is at most \(J\ge1\). Write
\[
 Q(R)=\operatorname{lcm}(1,\ldots,R),\quad M(R)=4Q(R)^3 .
\]

**Theorem.** For any \(L\ge1\), a segment of net gain at least \(4M(JL)\) contains \(L\) consecutive strictly positive jumps, all with cancellation one. In particular the required gain is at most \(\exp(O(JL))\), with an absolute constant.

**Proof.** Put \(R=JL\). Take \(x=M(R)(\lfloor a_0/M(R)\rfloor+4)\) and stop at its first crossing, the first index \(n\) with \(a_n\ge x\). Then \(x\ge3R\), \(x-a_0>R\), and \(n\ge L\). The last \(L\) input heights lie in \([x-R,x)\). The outputs are at least \(x-R\). Hence \(g_i<3\), so \(g_i=1\) throughout.

If these jumps include a descent, some such descent is followed immediately by a rise, since the final jump is positive and adjacent numerators differ. Write the three heights \(y+u,y,y+v\) with \(u,v>0\), and let \(d,e\) be the two choices. Elimination gives
\[
 (y+u)d^2+y+v=y(d+e),\qquad y\mid u d^2+v.
\]
Set \(t=x-y\). Each of \(t,u,v\) is between 1 and \(R\). Thus \(4tuv\mid x\), and
\[
 q=\frac yt=\frac xt-1\equiv-1\pmod{4uv}.
\]
The congruence forces \((u d)^2\equiv-uv\bmod q\). But with \(w=uv\), quadratic reciprocity gives
\[
 \left(\frac{-w}{q}\right)
 =-\left(\frac{w}{4w-1}\right)=-1 .
\]
Indeed \(q\equiv3\bmod4\), the Jacobi symbol with positive numerator \(w\) depends only on the odd denominator modulo \(4w\), and \(4w\equiv1\bmod(4w-1)\). This is impossible for a square. The argument handles all possible negative jumps with the same choice of \(x\).

Finally \(\log Q(R)=\psi(R)\le(\log4+4)R\) by the Chebyshev bound in Mathlib. This proves the estimate. \(\square\)

## 2. A prime cannot persist through arbitrary gain

When \(J=3\), a strictly ascending stretch of \(2k+4\) jumps contains \(k\) consecutive identical jumps. Here is the short argument.

* Every jump is 1 or 3. At an even middle height \(y\), successive jumps are equal. Indeed for preceding height \(z\) and following height \(f\), the identity \(z d^2+f=y(d+e)\) gives \(z+f\equiv0\bmod4\). Thus the jumps agree modulo 4. Every interior jump belongs to such an equal pair, since one endpoint is even.
* Two jumps by 3 force a multiple of 3 into the denominator. For the first input \(a,b\) the relations modulo 3 read \(ad=b+a,\ ae=bd+a\). They imply \(bde=0\bmod3\), also when \(3\mid a\). This multiple persists throughout the ascending stretch. Two jumps by 1 starting there would meet a multiple of 3 in the numerator, contradicting reduction.
* Number the jumps from zero. Either positions \(1,\ldots,k\) are all jumps by 1, or a pair of jumps by 3 ends by position \(k+1\). In the latter case every position \(k+3,\ldots,2k+2\) belongs to an equal pair after the arrival of 3 and is therefore a jump by 3.

Now let \(p>3\) be prime. A progression of \(p\) successive jumps of either size hits a multiple of \(p\). Hence if \(p\) divides every denominator through the segment, the net gain is strictly below
\[
 B_p=4M(3(2p+4))=16 Q(6p+12)^3,\qquad
 \log B_p\le 2\log4+9(\log4+4)(2p+4).                       \tag{C1}
\]
More generally, if \(p^k\mid b_0,\ k\ge1\), and the net gain reaches \(B_p\), some \(g_j\) before or on this crossing is divisible by \(p^{k+1}\). Otherwise the [local valuation law](proofs/Source.lean) preserves the initial exponent throughout. The Lean theorem for arbitrary finite segments is `Trace.power_loss`. The application `OddGreedy.Source.upstream_power_loss` allows any starting index \(s\ge6\) and uses a rise bound only on the segment in question.

This improves the [previous single-prime bound](repo-latest/docs/R2_AUDIT.md#2-one-prime-crossing-obstruction-for-rises-at-most-three) from \(\exp(O(p\log^2 p))\) to \(\exp(O(p))\). The two bounds concern **net numerator gain**, with no restriction on the number or size of earlier downward jumps. Neither bound controls the number of steps.

## 3. A smaller period on paper

For \(J=3\) one can use \(M_*(R)=12Q(R)\) in the first crossing argument. In the putative turn \(t\mid x\), hence \(t\mid y\). Also \(\gcd(y,u)=1\), because any common divisor would divide \(y+u\) and \(y\), two adjacent numerators on a cancellation-free step, and so divide the denominator at input as well. Therefore \(\gcd(t,u)=1\) and \(tu\mid Q(R)\). Since \(v\) is 1 or 3, \(4tuv\mid12Q(R)\), as required. In particular \(48Q(6p+12)\) also suffices in (C1). For a general cap \(J\), \(4 Q(J) Q(JL)\) works for the positivity theorem by the same reasoning.

## 4. A bound for growing sets at each individual time

Assume now that the numerators are unbounded and rises are eventually at most three. Work on such a tail. For \(Y\ge5\) let \(S_Y\) consist of the primes from 5 through \(Y\). Then for **every** \(i,Y\),
\[
 \log (b_i)_{S_Y}+\log (d_i)_{S_Y}\ \ll\ a_i+Y.               \tag{C2}
\]
The implied constant is absolute. This is an elementary result, without a bound on cancellation.

First, for any \(p^e\mid b_i\), \(p>3\), \(e\ge1\), (C1) at the first gain of \(B_p\) gives \(p^{e+1}\le g_t<a_t<a_i+B_p\) for some \(t\). Thus
\[
 e\log p\le \log a_i+O(p).
\]
Next put \(Z=\max(a_i,Y)\). There is **at most one** prime in \(S_Y\) whose exact power in \(b_i\) is greater than \(4Z\). Otherwise write these two powers \(p^e,q^f\) with \(p<q\). Use the [shifted two-prime obstruction](repo-latest/docs/THEORY_REPORT.md#4-a-sharper-theorem-for-rises-at-most-three) at a level \(h\) strictly above \(a_i\) and at most \(a_i+3pq\). Namely take \(p\mid h,\ q\mid h+1,\ h\equiv1\bmod3\). Until the first exponent loss the only possible first landing at or above \(h\) is \(h+2\), by a jump of 3 from \(h-1\). Those two heights share a factor 3, impossible on a rise. Unboundedness therefore forces a first exponent loss before or on this crossing, at an input below \(h\). But that loss would cost
\[
 g_t\ge\min(p^{e+1},q^{f+1})>4Zp\ge a_i+3pq.
\]
This is impossible. The exceptional power costs \(O(Z)\) in log by (C1), and the others together at most \(\pi(Z)\log(4Z)=O(Z)\). This proves the denominator estimate. Since \(d_i\mid g_i b_{i+1}\), \(g_i<a_i\) and \(a_{i+1}\le a_i+3\), it also proves the label estimate.

For example, writing \(D_i=\log d_i\sim\kappa 2^i\), the whole part at primes \(5\le p\le o(D_i)\) has log \(o(D_i)\) at **every** late index. For any \(\theta>0\), there exists \(c_\theta>0\) such that the log at **all** primes \(p\le c_\theta D_i\) is below \(\theta D_i\) except at \(O_\theta(1+\log^*N)\) indices through \(N\). Indeed \(a_i=O(i+1)\) and the exceptional set for the missing prime 3 is controlled by [the smoothness theorem](SOURCE.md#lean-results) at \(S=\{3\}\). With \(T_i=\log(d_i/3^{v_3(d_i)})\), the Baker–Wüstholz estimate in [the prime-base argument](RAT_CHANGES.md#1-a-lower-bound-off-a-moving-set-of-primes) gives \(T_i\gg 2^i/(1+i)^C\). Thus a cutoff \(Y_i=o(T_i)\) even leaves \((1-o(1))T_i\) above it at every late step, including the exceptional steps for 3.

The direct route to boundedness via a single prime would need a gain bound below the cost of erasing that prime. In the simplest case this cost is \(p^2\), well below the exponential bound proved here.
