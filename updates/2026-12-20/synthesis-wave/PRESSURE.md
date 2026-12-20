# How often must a choice have two distinct prime divisors?

Fix a rational start as in the [synthesis report](SYNTHESIS_REPORT.md), and assume failure of eventual zero. Let \(a_i/b_i\) be the reduced remainder, \(d_i\) the choice at the next subtraction, and \(g_i\) the cancellation. The indices below are shifted by eight upstream remainder indices unless specified. Thus \(a_0/b_0\) is the remainder after nine choices. Write \(W_n=\omega(b_n)\), \(F_n=\sum_{i<n}\omega(d_i)\), and \(P_n=\#\{i<n:\omega(d_i)=1\}\).

The following bounds use one initial cut \(n\) and one later cut \(T\) with
\[
 T\ge n,\qquad a_T\ge a_n+3b_n,\qquad
 a_{j+1}\le a_j+3\quad (n\le j<T).                                      \tag{1}
\]
An unbounded trajectory with rises eventually at most three supplies such a crossing after every sufficiently late cut. The crossing may be extremely late. All lower bounds in terms of \(n\) below count actual **distinct steps** in \([n,T)\). None implies positive density in \(T\).

## 1. Nearly one later split choice per prime at the cut

Let \(n\ge a_0+5\), \(n+a_0\le 2^t\), and \(h=\lfloor\log_2 a_n\rfloor\). The theorem [upstream_power_interval](proofs/PressureFirst.lean) gives
\[
\begin{aligned}
 \#\{n\le j<T:\omega(d_j)\ge2\}
 &= (T-n)-(P_T-P_n)\\
 &\ge W_n-h-2 \ \ge n-h-t-3,\\
 F_T &\ge F_n+T-h-t-3.                                             \tag{2}
\end{aligned}
\]
The second lower bound uses the support estimate in [PincerLoss](proofs/PincerLoss.lean). With an eventual rise cap, \(h+t=O(\log n)\) for minimal \(t\). The fast branch \(3W_n\ge4n\) gives at least \(4n/3-O(\log n)\) split steps. The opposite inequality in (2), if strict, gives a single-interval termination test in [terminate_of_many_powers](proofs/PressureFirst.lean).

### Proof by tracking first disappearances

Follow the primes above three that divide \(b_n\) until the first time each disappears. Let \(S_i\) contain those still present throughout \([n,i]\). For \(p<q\) in \(S_i\) and **any** \(n\le k\le i\), the shifted CRT obstruction gives
\[
                         a_i<a_k+3pq.                              \tag{3}
\]
Indeed [R2Budget](refs/main-odd/proofs/R2Budget.lean) supplies
\[
 a_k<z\le a_k+3pq,\qquad p\mid z,\quad q\mid z+1,\quad z\equiv1\pmod3.
\]
The first crossing of \(z\) cannot land at \(z\) or \(z+1\) while both primes persist. Landing at \(z+2\) would require a jump from \(z-1\). Both adjacent numerators would then be divisible by three. This proves (3). Since \(pq\mid b_n\), (1) gives \(|S_T|\le1\).

Write \(D_i=S_i\setminus S_{i+1}\). If \(p\in D_i\), the valuation law [loss_price](refs/main-odd/proofs/R2Budget.lean) gives \(p^2\mid g_i\). The sharper observation [erased](proofs/PincerLoss.lean) is
\[
           p\mid d_i,\qquad p^{1+v_p(d_i)}\le g_i<a_i\le d_i.
\]
The last inequality uses the large-label estimate for \(i\ge a_0+5\). In particular this choice has at least two different prime factors.

If \(m=|D_i|\ge2\), take two distinct lost primes \(p<q\). Then \(p^2q^2\le g_i<a_i\), so \(6pq\le g_i\). From (3), \(a_i\le 2a_k\) for any \(k\) as above. The product of all \(m\) primes divides \(g_i\), hence \(4\cdot2^m\le4^m\le g_i\). The gap inequality gives
\[
             4\cdot2^m a_{i+1}\le g_i a_{i+1}<2a_i\le4a_k.
\]
Thus a simultaneous first loss decreases the binary logarithm of the height by at least \(m\) from **any earlier reference index** since \(n\). Start with \(k=n\) and reset \(k=i+1\) only after such losses. Their total number of lost primes is at most \(h\). All other first losses occur singly at distinct steps. At most two primes are left out, namely three and the possible last survivor, since the denominators are odd. This proves (2). The argument is checked in [collision and first_losses](proofs/PressureFirst.lean).

One paper consequence is a bound on the growth scale using only the number of split choices. Put \(H=a_T\), at a large record time, and choose
\[
 n=\left\lfloor\log_2\left(\frac{\log(H/4)}{\log(b_0+1)}\right)\right\rfloor.
\]
The height estimate \(b_n+1\le(b_0+1)^{2^n}\) and \(a_n<b_n\) give (1) for large \(H\). Here \(n\le T\) follows from the eventual rise cap. Consequently the number of split choices through that record is at least \(\log_2\log H-O(\log\log\log H)\). This permits very sparse exceptional choices.

## 2. A matching at individual deep drops

The finite theorem [matching](proofs/Pressure.lean) starts at any shift \(s\ge6\). For positive integers \(C,r,v,L,M\), define
\[
 D=\{j\in[n,T): a_j>L^2,\quad C a_{j+1}^{v+r}<a_j^r\}.
\]
Assume \(1\le r\le v,\ L>3\), and take nonnegative integers \(m,\ell,k\) satisfying
\[
 \begin{aligned}
 a_n&\le L^2, & (b_0+1)M&\le L, & M^{2r}&\ge C2^{v+r}4^v,\\
 2^\ell v^m&\le(v+2r)^m, & n&\le\ell k.
 \end{aligned}
\]
Then
\[
 \#\{p\mid b_n:p\text{ prime},\ p\ge L\}\le mk+|D|,
 \qquad W_n\le L+mk+|D|.                                            \tag{4}
\]
More precisely, all but at most \(mk\) of the large primes can be assigned to **distinct** steps of \(D\), each of which erases its assigned prime \(p\) with \(p^2\mid g_j<p^4\).

### Why a close pair forces a drop

For \(L\le p<q\) at the cut, the CRT crossing above forces a loss of \(u=p\) or \(q\) before the input reaches \(a_n+3pq\le4pq\). At that step
\[
              p^2\le g_j<a_j<4pq,\qquad g_j a_{j+1}<2a_j.
\]
Suppose \(p^{v+2r}>M^{2r}q^v\). If the drop test failed, these inequalities would give
\[
 p^{2(v+r)}\le C2^{v+r}a_j^v\le C2^{v+r}(4pq)^v,
\]
contradicting the scale choice. Also \(a_j>L^2\) and \(4pq<p^4\) by the separation failure, \(r\le v\) and the scale choice. Thus \(j\in D\) and \(u^2\mid g_j<u^4\). Two different primes satisfying both tests cannot be charged to the same step, since the product of their squares would divide the cancellation and be at least the smaller fourth power.

### Packing the remaining primes

Delete every large prime that can be charged this way. For every remaining pair,
\[
                    (q/M)^v\ge(p/M)^{v+2r}.
\]
The bottom prime divided by \(M\) is at least \(b_0+1\). With more than \(mk\) remaining primes, the top prime divided by \(M\) would therefore be at least
\[
 (b_0+1)^{((v+2r)/v)^{mk}}\ge (b_0+1)^{2^n},
\]
contradicting the height estimate. [PressureCore](proofs/PressureCore.lean) checks this argument with integer powers.

### What the matched choices must look like

At shift eight, if \(n\ge a_0+5\), [upstream_matching](proofs/PressureChoices.lean) gives more information. At every matched step,
\[
 \omega(d_j)\ge2,\qquad v_p(d_j)=v_p(b_j)=1,\qquad
 p^2<a_j,\qquad p\nmid b_{j+1}.
\]
Indeed \(v_p(g_j)=v_p(b_j)+v_p(d_j)\) since the prime disappears. Both valuations on the right are positive. If \(p^2\) divides one of \(b_j,d_j\), it divides both by the numerator equation, coprimality and \(p^2\mid g_j\). This contradicts \(g_j<p^4\). Thus the two valuations are one and \(v_p(g_j)=2\).

Take \(r=v=1,\ M=4C,\ m=53,\ \ell=84,\ k=\lfloor n/84\rfloor+1,\ L=\lfloor n/1000\rfloor\). The integer inequality \(2^{84}\le 3^{53}\) gives the required rate. For \(L\ge\max(4000,a_0,4C(b_0+1))\) and \(a_n\le L^2\), (1) forces at least
\[
                              367n/1000
\]
distinct primes of \(b_n\), each at least \(L\), on distinct later split choices with \(C a_{j+1}^2<a_j\). This is [many_splits](proofs/PressureChoices.lean). It uses \(W_n\ge n-L-1\), so there is no additional support hypothesis.

In particular, under an eventual rise cap of three the numerators are bounded if, on some tail, every choice is either a prime power or a **powerful number**, meaning every prime divisor occurs at least twice. The choices may mix the two types arbitrarily. Even a fixed finite set of primes allowed to occur just once in the second class causes no problem. The more general [bounded_of_split_floor](proofs/PressureChoices.lean) requires \(a_j\le C a_{j+1}^2\) only on split choices carrying such a sufficiently large prime to exponent one with \(p^2<a_j\).

## 3. Deeper one-step returns

Suppose the numerators are unbounded and rises are at most three on the shifted tail. For **every** positive integer \(C\) the following conclusions hold at arbitrarily late indices with arbitrarily large \(a_j\).

| Additional hypothesis | Forced return | Checked theorem |
|---|---|---|
| None | \(C a_{j+1}^{v+r}<a_j^r\) whenever \(1\le r\le v<2r\) | [returns](proofs/PressureReturns.lean) |
| \(3W_n\ge4n\) at arbitrarily late cuts | \(C a_{j+1}^{200}<a_j^{51}\) | [fast_returns](proofs/PressureReturns.lean) |
| \(30F_n\ge59n\) at arbitrarily late cuts | \(C a_{j+1}^5<a_j\) | [fifth_returns](proofs/LabelReturns.lean) |

For the first row, the original fixed-start [support theorem](refs/lab-D/r2/Support.lean) is applied at subtraction count \(s+n+1\). Choose \(m=2v,\ell=2v+1,k=4L,n=\ell k\). For sufficiently large \(L\), [from_rank](proofs/PressureReturns.lean) forces at least \(L\) distinct returns. For the second row choose \(m=109,\ell=82,\ r=51,\ v=149,\ M=32C\). The rate \(109/82<4/3\) gives at least \(n/350\) returns for sufficiently late qualifying cuts. The third row uses the [rounded cancellation budget](proofs/Rounded.lean), which controls \(W_n\) from below using \(F_n\). The [combined inequality](proofs/Synthesis.lean) with \(m=12,\ell=7,r=1,v=4\) then gives at least \(n/1000\) returns for sufficiently late qualifying cuts.

[Unified.lean](proofs/Unified.lean) strengthens the last row at shift eight. Under an eventual rise cap and \(25F_n\ge49n\) at arbitrarily late cuts, the choice at each of the counted fifth-root drops must carry an old prime to exponent one together with another prime. The proof uses \(m=53,\ell=31\), with the precise count and hypotheses in [the joint test](SYNTHESIS_REPORT.md#5-a-single-lean-entry-point-and-a-stronger-fifth-root-test).

The first row implies a comparison with every exponent strictly above \(1/3\), using the immediately preceding numerator. The earlier [running-maximum theorem](refs/main-odd/R3_EXTREMAL.md#3-a-return-below-the-cube-root-for-rises-at-most-three) attains exactly \(1/3\) with the maximum to date. The general preceding-numerator result leaves that endpoint open. The other two rows cross it under additional assumptions.

A lower bound opposing one of these conclusions at all large inputs gives boundedness. For example [bounded_of_few_powers](proofs/LabelReturns.lean) uses the last row. Boundedness alone leaves open an infinite bounded trajectory. Neither (2) nor (4) excludes a counterexample with extremely sparse first losses spread over very long times.
