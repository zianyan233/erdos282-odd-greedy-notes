# Odd greedy #282: carried fees, parity transfer, and a fixed-height obstruction

**Status: OPEN_PARTIAL.** This update gives conditional arithmetic theorems and exact finite witnesses for the odd-greedy variant of [Erdős Problem #282](https://www.erdosproblems.com/282). It does not settle HighExclusion or the conjecture, classify all bands, or exhibit an infinite integer orbit. The proofs below are ordinary mathematics, supported by exact integer replay; **this update has not been Lean-verified**.

The owner baseline is [commit 23fc21d3](https://github.com/zianyan233/erdos282-odd-greedy-notes/commit/23fc21d3e055623e4058d52aa5f2baa498633b45), with unchanged mathematics from [6d031147](https://github.com/zianyan233/erdos282-odd-greedy-notes/commit/6d03114793951f850c3bffe91e94411864a42b98). The owner definitions used are `Band` and `band_until` (BurnBand.lean blob `588cf47e741b0dc25bbecf1d4e76d65ba1c7050e`), `DeepDrop` (PrimeBands.lean blob `7d4bcafe6bcc43844fd7a7ac1670cbdcbe870ec6`), and the raw real-power test (IntersectionNew.lean blob `741329cb55cf31c7f4a30fe0244b58f257d84e59`).

## 1. Physical rows and work phase

A positive nonterminal reduced row has head \(x\), odd denominator \(B\), and least odd choice \(q>B/x\). It satisfies
\[
0<xq-B=f y<2x,\qquad B'=\frac{Bq}{f},\qquad f=\gcd(xq-B,Bq),
\]
with primitive destination \(y/B'\). Consecutive heads are coprime and have opposite parity. On a segment of \(T\) rows define work \(W=3T-(h_{\mathrm{end}}-h_{\mathrm{start}})\).

For actual successive rows \(x\to y\to z\) with choices \(q,q'\) and fees \(f,g\), elimination gives
\[
f y(q+q')=xq^2+fgz.
\]
At an even center \(y\), \(x+fgz\equiv0\pmod4\). Pairing disjoint odd-to-odd rows therefore gives the exact mixed-fee rule
\[
 W/2\equiv\sum_{p\equiv3\ (4)}\sum_i v_p(f_i)\pmod2.
\]
A unit \(+3\) bookend may be included for pairing at zero work. If \(p\) is carried at fixed valuation \(e\), the contribution equals its choice exposure \(\sum_i v_p(q_i)\). On a fixed-valuation row \(t=v_p(f)=v_p(q)\le e\), the normalized \(p\)-adic unit \(U=B/(p^e x)\) satisfies
\[
 U'=U\left(1+\frac{B}{fy}\right),\qquad v_p(U'-U)=e-t .
\]
This follows from the denominator identity and \(xq=B+fy\); \(x,y\) are units at \(p\). A paid prime need not be erased. In fact full erasure of an old \(p\) in one row requires equal input and label valuation \(e\ge1\) and pays \(p^{2e}\). When those valuations differ, the output valuation is their maximum. Thus full erasures alone cannot cause a mixed-fee work twist. Conversely a subcritical odd payment can twist work while leaving any fixed bounded precision of \(U\) unchanged.

### Unit-fee selected-band consequence

For a unit-fee stretch, give an edge from even \(e\) to odd \(o\) phase \((e/o)\), and one from odd \(o\) to even \(e\) phase \((-e/o)\), using the Jacobi symbol. The true triple has \((xq)^2\equiv-xz\pmod{2y}\). An odd center does not change phase. At an even center \(y=2^k d\), \(d\) odd, its two odd flanks are opposite modulo 4. Quadratic reciprocity and the square condition give \((d/x)(d/z)=1\); the phase ratio is \((-1/x)((2/x)(2/z))^k\). For \(k\ge2\), \(xz\equiv7\pmod8\), making the \(2\)-factor one; for \(k=1\) it already has exponent one. The supplementary laws now identify the ratio with \((-1)^{(6-(z-x))/4}\). The paired work exponent telescopes. A unit \(+3\) bookend has phase \((-3/o)=(o/3)\). Thus for a truly \(+3\)-bookended unit-fee stretch with old \(3\), \(W\equiv4\pmod8\) for a class change modulo 3 and \(W\equiv0\pmod8\) without one. Combining with the signed work modulo 6 yields \(W\equiv20,4,0\pmod{24}\) for the classes \(1\to2\), \(2\to1\), and unchanged, respectively.

For the owner’s actual selected extrema, let \(p\ge300\) be prime and \(p^2=12n+1\), where \(n\) is even. The low end is a last head at most \(9n\); the high end is a first later head at least \(10n+1\). Under the owner unit-fee, old-\(3\), cap-\(+3\) hypotheses both outer edges are \(+3\). A lower \(+1\) would start at the forbidden \(9n\). An upper \(+1\) would start at \(10n\). Its predecessor is at most \(10n\) and has opposite parity, so enters by \(+1\) or \(+3\). Two \(+1\) edges meet a forbidden multiple of 3; the \(+3,+1\) possibility gives \(-(10n-3)(10n+1)\equiv3\pmod4\), contradicting the odd square at the even center. Hence the work congruence applies to the **whole selected band**; it is not asserted for arbitrary witnesses or nonunit connectors.

For a separate conditional inter-band constraint, suppose an earlier actual band ends carrying \(p^e\), \(p\ne3\). Suppose a later owner prefix-band witness at \(P\ge20p\) both forces \(p\) absent by its start and supplies the prefix head cap \(P^2\), and suppose the intervening rows obey \(x\le C y^3\). At the first decline below \(e\), the incoming valuation \(E\ge e\) must equal the label valuation and the fee is at least \(p^{2E-e+1}\ge p^{e+1}\). The strict raw gap then gives \(p^{3(e+1)}<8CP^4\). This is an explicit spacing condition conditional on those true prefix assumptions, not an upper bound on future waiting time.

## 2. Two real carried-prime twists that cancel modulo four

One literal odd-greedy word is

    heads: 190636 -> 190639 -> 80200 -> 80203 -> 296 -> 299
    fees:           1         3        1       503      1

The first and middle unit bookends cross \(503\cdot379=190637\) and \(317\cdot253=80201\) in their actual owner height levels. Both have the pointwise small-prime avoidance and roughness required at those local rows. Every displayed edge obeys the cap \(y\le x+3\) and cubic \(x\le y^3\).

* With initial denominator `72925081345317786266665605839134679291871626739206856131296269`, the valuations at \((3,317,503)\) are \((2,1,1)\) throughout; the \(503\) fee is paid without erasure.
* With initial denominator `31177184082011186106012822036734370404092112112400864885801312269`, the valuations are \((2,1,2)\), with normalized units constant modulo their primes at \((1,91,435)\). The only nonzero choice valuations at these three primes are \(v_3(q)=1\) on the first connector and \(v_{503}(q)=1\) on the second connector.

The odd-to-odd work values are \(110442\) and \(79910\), both \(2\bmod4\); their sum \(190352\) is \(0\bmod4\). The two controls have raw heads \((190636,190639,240600,240609,446664,451191,651888,611145)\), explicitly retaining the accumulated scale \(3\cdot503\). The two reduced lookaheads are \(299\to16\to5\) with fees \(27,3\). The first lookahead lowers the \(3\)-valuation; it is outside the five-edge carrier claim. The right bookend \(296\to299\) is not a protected \(p\ge300\) wall.

The replay checks one common positive real parameter for the actual raw Test at ranks 0–5. In raw notation put \(S_0=1\), \(S_{i+1}=2a_iS_i^2\), \(w_i=t^{2^i}/S_i\), \(C_i=2b_i+a_{i+1}\), and \(Q_i=4b_i(b_i+a_{i+1})+2a_i a_{i+2}\). It checks oddness, divisibility, the raw floor \(b_i\ge128(2^ia_0)^3\), and strict squared error \(|w_i^2-Q_i|<1/4\) at all six ranks with \(w_5^2=Q_5\). Raising the inequalities to integer powers certifies them exactly, including the nearest integer \(C_i\) and recovered denominator.

The same five-edge word admits arbitrary prescribed finite carried-unit precision at all three primes simultaneously. For desired precisions \(k_p\ge1\), take \(e_3\ge k_3+1\), \(e_{317}\ge k_{317}\), \(e_{503}\ge k_{503}+1\). The replay lists fixed noncarrier residues modulo \(p^{1+\sum_i v_p(h_i)}\); start in those residues. The target-word rational map \(B\mapsto B(B+fy)/(fx)\) consumes at most \(v_p(x)\) digits at each such prime and preserves the literal divisibility, oddness and coprimality tests. Independently prescribe \(B_0\equiv p^{e_p}h_0U_0\pmod{p^{e_p+k_p}}\) at each carrier with \(U_0\) a unit. Its payment is subcritical, so the choice has exactly the fee valuation there, the denominator retains \(e_p\), and no hidden cancellation occurs. Any possible other fee factor divides a destination head and is ruled out by the noncarrier tests. CRT gives arbitrarily large seeds, and the positive raw gaps \(0<fy<2x\) identify the actual least odd choices. The formula for \(U'-U\) proves the claimed simultaneous precision.

Large CRT representatives also retain a strict common finite Test at ranks 0–5. The terminal head 299 is nonterminal and gives a positive even successor, thus two actual raw lookaheads exist. Their raw heads satisfy \(a_6<2a_5,a_7<4a_5\). If \(A\) bounds all raw heads, then \(|Q_i-C_i^2|\le2A^2\) and \(Q_i=2a_iC_{i+1}\). With \(w_5^2=Q_5\), backward squaring \(w_i^2=2a_iw_{i+1}\) gives \(|w_i-C_i|\le2A^2/b_0\) for \(b_0\ge2A\), by dividing the difference of squares by \(w_i+C_i\ge2b_0\). Taking \(b_0>16A^3\) and at least \(128(32a_0)^3\) gives the claimed error, nearest check and raw floor. The replay includes a further actual seed with precisions \((5,5,3)\). This argument does not assign specific lookahead fees or deeper height guards across the entire family.

## 3. Why the \(503\) twist cannot stay above the \(317\) floor

The owner \(p=317\) height interval is \([75364,83743]\). We allow any higher heads and assume only the *lower* floor \(L=75364\). Consider old primes \(O=\{3,317,503\}\). A wall of three consecutive integers each divisible by a prime in \(O\) cannot be crossed upward with a cap of \(+3\) while they remain old. If the wall starts at \(c\), a row leaving \(x\le c-1\) and staying at least \(L\) has \(f\le\lfloor(2c-3)/L\rfloor\). If this is smaller than each old prime’s square, no old prime can be fully wiped on that row. Thus retention and the height ceiling bootstrap simultaneously.

The three-cell walls are exactly the six CRT starts \(98586,98587,197174,281177,379764,379765\pmod{478353}\), assigning the three distinct primes in all orders. In particular \(98586,98587,98588,98589\) form a four-cell wall, and \(197174,197175,197176\) form the next relevant wall above the \(p=503\) crossing.

* From \(190639\) with the three old primes, a floor-preserving cap-three continuation remains at most \(197173\); \(f\le5<9\) bootstraps retention. It can use only fees \(1,3,5\), and only fee 3 can twist modulo four. If all three primes are still carried at a later \(503\)-supported payment, its landing is at most 783 even with no lower floor.
* From \(80203\) with the three old primes, a floor-preserving cap-three continuation remains at most \(98585\) and **all fees are one**. Indeed \(2\cdot98585<3L\). In particular no delayed nonunit correction can undo the preceding twist before exiting the floor. Even without a lower floor, the first subsequent nonunit fee must land at most 65722: while the rows are unit the same wall holds, and at that first nonunit row the raw size bound and alternating parity give this maximum. It is attained by the isolated prepared state \(98585\to65722\) with fee 3 and seed `14874930436331621632025043369`, but that state has not been shown reachable from \(80203\).
* A fee 5 in the higher floor-preserving interval lands at most 78868, below the four-cell wall, so all later fees are one as long as the floor persists. A fee 3 landing above the four-cell wall needs source at least 147887 by size and parity. This does not preclude two earlier fee-3 payments.

For the *immediate* fee-503 correction at \(80203\) followed by a unit \(+3\) bookend, the earlier landing \(296\) is exactly maximal. Writing \(y\) for the landing, the triple \(80203,y,y+3\) with fees \(503,1\) forces \(y\equiv0\pmod8\) by the congruence modulo 4 and then modulo 8 in Section 1. The raw gap gives \(y\le318\). Above 296 this leaves 312, forbidden by old 3, and 304. For \(p=577\), \(80203=139p\) and \(80200\equiv-3\pmod p\). The preceding unit step makes the denominator at \(80203\) congruent to \(B^2/(-3)\), where \(B\) is the denominator at \(80200\). The outgoing fee-503 step requires it to be \(-503y\). This would give \(B^2\equiv3\cdot503\cdot304\equiv21\pmod{577}\), a nonsquare: \((3/577)=1\) and \((7/577)=(3/7)=-1\). This leaves 296, which the same-seed witness attains.

The owner’s eventual cubic condition is weaker than this fixed lower floor. The low finite witness obeys the cubic condition along its displayed edges and does not contradict the conditional obstruction.

## 4. A timing obstruction for two fee-three payments before the lower crossing

Suppose the same outer unit \(+3\) crossings are used, and exactly two interior fees are 3 with all other fees one. If \(N\) is the number of physical edges including the bookends, **\(N\equiv1\pmod4\) and \(N\ge9\)**. The length-five exclusion uses actual recurrence identities, not a failed search. Existence at length nine or any other allowed length is not asserted.

Use the true raw heads \(a_i=G_i h_i\), raw denominators \(b_i=G_i B_i\), \(G_{i+1}=G_i f_i\). Now \(a_iq_i-b_i=a_{i+1}\) and \(b_{i+1}=b_iq_i\), with the actual odd choices. At a raw odd–even–odd triple with heads \(X,A,Z\) and source denominator \(b\), write \(V=b(b+A)/X\). Since \((V+Z)/A\) is odd, multiplying its congruence modulo \(2^{v_2(A)+1}\) by \(X\) gives
\[
 b^2\equiv-XZ\pmod{2^{v_2(A)+1}}.
\]
Thus odd raw heads flip modulo four every two edges. The first odd head \(190639\) and the last \(9\cdot80203\) agree modulo four, so \(N\equiv1\pmod4\).

If \(N=5\), the raw heads after the first bookend would be \(X=190639,A,Z,C=9\cdot80200,D=9\cdot80203\). Here \(X\equiv15,D\equiv3\pmod{16}\) and \(v_2(C)=3\). Writing \(W\) for the raw denominator at \(Z\), the last even pair needs \(W^2\equiv-ZD\pmod{16}\), hence \(Z\equiv5\pmod8\). The first even pair forces \(v_2(A)=1\) (otherwise \(-XZ\equiv5\pmod8\)). For \(m=A/2\) odd, the intermediate denominator satisfies \(V\equiv m^2-\epsilon\pmod{16}\), \(\epsilon\in\{0,4\}\), by completing \((b+m)^2\) and using \(X\equiv-1\). The next denominator is \(W=V(V+Z)/A\). The two cases \(m^2\equiv1,9\pmod{16}\) give the following incompatible squares:

| \(Z\bmod16\) | \(W^2\bmod16\) forced by the first pair | \(W^2\bmod16\) required by the last pair |
|---|---:|---:|
| 5 | 9 | 1 |
| 13 | 1 | 9 |

This eliminates \(N=5\); \(N=1\) has no such interior fees. The accompanying finite arithmetic checks all entries of the table.

## Reproducibility

Run the independent, dependency-free exact replays from this directory:

    node replay-connectors.js
    node replay-wall.js
    node replay-timing.js

They use exact integer arithmetic. The connector replay checks three actual starting denominators and the common strict raw Test at six ranks per seed. The wall replay checks the CRT wall arithmetic, the sharp immediate landing and the prepared one-step extremizer. The timing replay checks the constant-size modular table, not a search for length-nine paths.
