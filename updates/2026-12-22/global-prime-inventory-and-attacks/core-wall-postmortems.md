# Direct core-wall post-mortems (2026-12-22)

**Status: OPEN_PARTIAL.** Brief honest post-mortems of two direct global attacks; neither solves Erdős #282.

## 1. Integral Newton-polynomial rigidity

**I did not obtain an unconditional proof or disproof of Erdős #282.**

**(a) Direct attack — integral Newton-polynomial rigidity.** For a hypothetical infinite tail \(a/b\) with choices \(n_i\), I constructed
\[
F(z)=\prod_{j\ge0}\left(1+\frac{2z+1}{n_j}\right),\qquad
T_i(z)=\prod_{j<i}\left(z+\frac{n_j+1}{2}\right)\in\mathbb Z[z].
\]
Writing \(Q_i=2^{-i}\prod_{j<i}n_j\) and \(D_i=Q_i\sum_{j\ge i}1/n_j\), I attacked termination through the approximation
\[
T_i=Q_iF-D_i(2z+1)F+O_R(n_i^{-1})
\]
on every fixed complex disk. The positive \(D_i\) decrease strictly, with gaps at least \(1/(b2^{i+1})\).

**(b) Exact failure.** I needed an integer-valued continuous linear functional annihilating \(F\) but not \((2z+1)F\), so that discreteness would contradict those gaps. Rationality supplies the correct annihilator
\[
L(g)=a\,g(-1/2)-\tfrac b2g'(-1/2),
\]
but its moments \(L(z^k)=(-1/2)^k(a+bk)\) are dyadic, not integral.

**(c) Exact missing object.** An exponentially bounded integer moment sequence \(c_k\) satisfying
\[
\sum_k c_k[z^k]F=0,\qquad \sum_k c_{k+1}[z^k]F\ne0.
\]
I could not construct this integral replacement for the rational derivative relation. The conjecture remains unresolved in my analysis.

## 2. Interlocked continued-fraction square determinants

I did not obtain an unconditional proof or disproof of Erdős #282.

**(a) Direct attack — interlocked continued-fraction rigidity.** For a hypothetical infinite greedy tail \(a/b\), I split the expansion into its even- and odd-indexed subseries, obtaining alternating rational approximants \(p_i/q_i\) to the same irrational number, with
\[
q_{i+2}=n_iq_i,\qquad p_{i+2}q_i-p_iq_{i+2}=(-1)^i bq_i^2.
\]
I tried to exploit these exact square determinants together with the global continued-fraction structure.

**(b) Exact failure.** Writing \(D_i=|p_{i+1}q_i-p_iq_{i+1}|\), the comparison between successive marked convergents reduces to
\[
\frac{n_i}{bq_i^2}-\frac{q_{i+1}}{D_iq_i}
=\frac{D_{i+1}}{bD_iq_i^2}.
\]
I could not force this difference to reach \(2/(bq_i^2)\) at any index. The intervening continued-fraction digits remain uncontrolled, even for the specified eight-letter cycle.

**(c) Missing object.** A global rigidity principle forcing \(D_{i+1}\ge 2D_i\) somewhere along two such interlocked sequences of marked convergents with odd denominator quotients and the exact square determinants above. I could neither establish that principle nor construct an infinite integer realization violating it.
