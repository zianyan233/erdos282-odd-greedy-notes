# Erdős 282 through ceiling 42

**The conjecture remains open.** The Lean development reduces it to two exclusions, proves a two-jet criterion for all five periodic words, and gives joint transcendence and quantitative separation theorems for the wave and its derivatives. A finite carry calculation cancels the mean order in a sum of second jets. Neither that identity nor the Padé tests exclude every passing transcendental parameter.

## Main theorem

[Unified.unrestricted_measured_jets](proofs/Reduction.lean#L76) is in the namespace `OddGreedy.PowerTest`. For **every** real cutoff `T` its statement is

```lean
(type_of% @Erdos282.erdos_282) ↔ CycleExclusion T ∧ HighExclusion T
```

* **Five cycles.** Exclude `Test (Box42.cycle r) t` for $r<5$, $t>T$ satisfying [CycleCandidate](proofs/Candidates.lean#L102). [candidate](proofs/Candidates.lean#L124) proves every restriction from the test. [forty_two_measured](proofs/Reduction.lean#L43) identifies this branch alone with `TerminatesThrough 42`.
* **Large primitive symbols.** [HighExclusion](proofs/Reduction.lean#L31) starts at a decoded $43\le k\le\lfloor t\rfloor$ with $256k^3+2\le\operatorname{nearest}(t)$. The first two symbols are coprime and primitive symbols are at least 43 arbitrarily late. [Profile](proofs/AllWords.lean#L70) imposes transcendence of the wave powers and centered residuals, cubic size and congruence restrictions, quantitative bounds, and the direct termination slices at **every** reduced suffix with numerator 2, 3 or 4. Positive eventual periods are multiples of eight. Each periodic eight-letter window has two distinct odd primes to odd multiplicity in the specified odd letters, with the phase and neighbour restrictions. Recurrence to a bounded set of symbols already forces the two-prime condition eventually.

[unrestricted_integer_jets](proofs/Reduction.lean#L142) gives a second formulation. For any prescribed natural cutoff $M$, replace the entire five-cycle branch by the following statement. Every odd $z\ge\max(M,\mathrm{floorB}(r))$ coprime to the initial letter has a **finite positive return** where [ReturnJet](proofs/Reduction.lean#L93) fails. This uses only integer and rational arithmetic. No uniform bound on that return time is proved. Restarting at whole turns or at large primitive symbols proves the cutoff freedom in the two branches.

The proof uses the [ceiling-42 classification](ref-lane2-ceiling42/proofs/Classification.lean) and [prime-support reduction](ref-lane2-ceiling42/proofs/RoundThree.lean), extends [lane 1](ref-lane1-cycles/STATUS.md) to five words and incorporates [lane 3's wave results](ref-lane3-slices/proofs/GlobalWaveTranscendence.lean) and [termination slices](ref-lane3-slices/proofs/UpstreamDirectSlices.lean). The target is referenced through its type. The target declaration itself supplies no proof.

## Bounds checked in Lean

Write $A_i$ for the repeated letter and $b_i=\mathrm{witness}(A,t,i)$. The two size columns are lower bounds for a passing test in the displayed phase.

| $r$ | Word | $b_0$ | $t$ | Regular odd primes | $(p,d,\epsilon)$ |
|---|---|---:|---:|---|---|
| [0](proofs/Bound0.lean) | 8, 11, 16, 13, 16, 11, 8, 13 | $2^{42}$ | $2^{43}+10$ | 11, 13 | $(11,2,0)$ |
| [1](proofs/Bound1.lean) | 19, 20, 29, 20, 19, 34, 25, 34 | $2^{42}$ | $2^{43}+19$ | 5, 17, 19, 29 | $(5,4,0)$ |
| [2](proofs/Bound2.lean) | 16, 19, 32, 29, 26, 23, 34, 29 | $2^{50}$ | $2^{51}+18$ | 13, 19, 29 | $(13,1,0)$ |
| [3](proofs/Bound3.lean) | 23, 24, 25, 36, 23, 30, 37, 30 | $2^{42}$ | $2^{43}+23$ | 3, 5, 23, 37 | $(23,2,0)$ |
| [4](proofs/Bound4.lean) | 24, 35, 36, 37, 40, 27, 32, 37 | $2^{46}$ | $2^{47}+34$ | 37 | $(37,2,1)$ |

[Local.lean](proofs/Local.lean) proves the modular probe, lifting, merging and final rejection rules. [certificates.py](experiments/certificates.py) generates the finite lists. Lean checks each cover and every remaining rejection by kernel reduction. The separate 120-bit computations below do not enter any Lean proof.

## Derivative test and second pole

For $B_0=X$, $c=A_{i+1}$ and $B_{i+1}=B_i(B_i+c)/A_i$, let $F=B_8$. [Jets.lean](proofs/Jets.lean) proves the composition identity and differentiates the rational polynomials before evaluation. At $z=b_0$ put

$$
V_i=B_i(z),\qquad D_i=B_i'(z),\qquad H_i=B_i''(z)/2,\qquad L_i=\prod_{k<i}A_k.
$$

Cofinal integral returns imply integrality at every intermediate index by backward divisibility of denominators. On this integral sequence, $V_i=b_i$, $D_i=N_i/L_i$ and $H_i=M_i/L_i^2$, with $N_0=1$, $M_0=0$ and

$$
N_{i+1}=(2b_i+c)N_i,\qquad M_{i+1}=A_i\big((2b_i+c)M_i+N_i^2\big).
$$

[proposition_one](proofs/Legality.lean#L131) proves the derivative criterion of [R2_ADELIC, Proposition 1](ref-synthesis-odd/refs/main-odd/repo-latest/docs/R2_ADELIC.md) on cycle 0. For odd $z>16$, legality is equivalent to arbitrarily large $j$ with $F^j(z)$ integral and $\mathrm{den}(D_{8j})=(2^{10}11^2 13^2)^j$. The [3533 example](proofs/Wander.lean#L50) grows strictly and enters $b_i\in A_i\,2288\mathbb Z$ at $i=3$. Every return is integral and every positive return fails the slope condition.

The [general criterion](proofs/Legality.lean#L116) accounts for ramification. Put $R=L_8/16$, and write $2b_i+c=\delta u_i$ with $\delta=\gcd(2,c)$. Let $P$ be the product of the regular odd primes in the table. At row $i$ remove the full part of $u_i$ supported on primes of $R$ outside $P(2/\delta)(c/\delta)$. Write $C_j$ for the product removed through $8j$ steps. [JetFilter.lean](proofs/JetFilter.lean) computes it from the fixed word and rational evaluations alone, using the absolute numerators for the digits. For $z>\max_i A_i$, legality is equivalent to oddness, coprimality with $A_0$, and cofinally many integral returns with

$$
\operatorname{den}(D_{8j}/C_j)=R^j.
$$

For a legal start the **raw** denominator is $R^j/\gcd(C_j,R^j)$ at every return. On cycle 0, $C_j=1$. The correction matters already on cycle 1. Each of the two occurrences of $c=34$ contributes the even factor $b_i+17$ in $u_i$ for an odd input. Since $v_2(R)=2$, those factors cancel the entire dyadic denominator. The retained slopes force the required units at the next letters. If evenness were acquired it would persist through singly even divisors and conflict with a later letter divisible by four.

[double_pole](proofs/DoublePole.lean#L158) gives the last column of the table its meaning. For every $j\ge1$,

$$
v_p(\operatorname{den}D_{8j})=dj,\qquad
v_p(\operatorname{den}H_{8j})=2dj-\epsilon.
$$

The proof follows the coupled numerators through a short suffix after a division by $p$. Modulo $p$, $(M_{8j}/A_7)/N_{8j}^2$ lies respectively in $\{5\},\{4\},\{9\},\{9\},\{30,22\}$. In the last word $A_7=37$ accounts for the one-digit defect. [two_jet_iff](proofs/Reduction.lean#L108) includes both valuation equalities in the cofinal equivalence.

## Wave and derivative separation

Let $Q_0=1$, $Q_{i+1}=2A_iQ_i^2$, $W_i(y)=y^{2^i}/Q_i$ and $x=t^{2^n}$. The witness satisfies $|W_i(t)-2b_i-A_{i+1}|\le1$.

* For fixed natural $C$, [cycles_measure](proofs/Measures.lean#L504) gives a common $D$ with $|x-p/q|>x^{-D}$ for all $p\in\mathbb Z$, $1\le q\le x^C$.
* For fixed $C,d$, [polynomial_symbol](proofs/Measures.lean#L752) gives $|P(x)|>x^{-E}$ for all nonzero integer polynomials of degree at most $d$ and coefficient height at most $x^C$. One exponent works for all words at positions $A_n\le K$ with $K$ fixed. [degree256](proofs/Candidates.lean#L36) takes $K=42$, $d=256$ on the five cycles.
* [joint_transcendence](proofs/TransJet.lean#L71) uses derivatives in **the original parameter**. At every $s\ge2$, put
  $$
  \Delta_s=\big(W_s(t)-(2V_s+A_{s+1}),\ W_s'(t)-2D_s,\ W_s''(t)-4H_s\big).
  $$
  For real algebraic coefficients $\alpha,\beta,\gamma,\delta$, if the first three are not all zero, $(\alpha,\beta,\gamma)\cdot\Delta_s+\delta$ is transcendental. After the rational shifts, the positive powers of $t$ have the distinct degrees $2^s,2^s-1,2^s-2$. Transcendence of $t$ over the real algebraic numbers proves the result. Polynomial relations among the powers still exist.
* [joint_jet_measure](proofs/Discrepancy.lean#L154) gives a single exponent across **all windows**. Set $s=n+8$ and $g(y)=y^{256}/Q_s$. Replace the three real entries $W_s(t),W_s'(t),W_s''(t)$ above by $g(x),g'(x),g''(x)$ to obtain $\widetilde\Delta_n$. For every $C$ there is an $E$ independent of $r,t,n$ such that
  $$
  \left|(u,v,w)\cdot\widetilde\Delta_n+d\right|>x^{-E}
  $$
  for every nonzero integer vector $(u,v,w,d)$ of maximum norm at most $x^C$. Here differentiation on the real side is with respect to $x$, while the rational jet is evaluated at $b_0$. The argument bounds $N_i\le 2^i b_i L_i$ and $M_i\le 4^i b_i L_i^2$, clears $L_s^2$, and invokes the [real jet bound](proofs/WaveJet.lean#L111) with height exponent $C+1284$.

These exponents are existential. The height range grows with the dyadic scale. This leaves open unrestricted rational approximation at a single fixed $t$.

## Carry rows

The model comes from [Absolute spectral height inequalities](ref-atg-pdfs/spec-height.pdf), especially the [layer calculation in §2](ref-atg-texts/spec-height.txt#L650), [order filtration in §8](ref-atg-texts/spec-height.txt#L9950), [monomial flag (9.1)](ref-atg-texts/spec-height.txt#L11660) and [carries (9.14)](ref-atg-texts/spec-height.txt#L12431). Here the layers are ordinary Taylor coefficients of rational polynomials. The paper's Witt-vector thickening uses a different derivative and algebraic marks. The passing $t$ is transcendental, so the argument here uses finite identities and makes no inference of vanishing spectral energy.

Let $h=\lfloor(U+V)u\rfloor-\lfloor Uu\rfloor-\lfloor Vu\rfloor$. [Carry.lean](proofs/Carry.lean) shows $h\in\{0,1\}$. More generally take any nonnegative integral trace $h$ and spacing $0\le a\le2h$. For $l=2m$ use $q_i=lh+a(i-m)$, $0\le i\le l$. [moments](proofs/Moments.lean) proves the mean $lh$ and the weighted identity $6\sum_i q_i(2i-l)=l(l+1)(l+2)a$.

At a fixed orbit index $n$, put
$$
S(k)=\frac{(B_n^{k+2})''(z)}{2V_n^k}
=\frac{k+2}{2}\big((k+1)D_n^2+2V_n H_n\big).
$$
[trace_cancellation](proofs/Moments.lean#L75) proves for every $k\ge0$
$$
24\sum_{i=0}^l\left(S(k+q_i)-S(k+lh)\right)
=l(l+1)(l+2)a^2D_n^2.
$$
The trace and the entire $H_n$ term disappear. [test_carry_rows](proofs/Carry.lean#L128) also shows that among three consecutive orders $q_i\ge2$ with positive admissible spacing on a carry, at least one power $B_n^{q_i}$ has both denominator valuations $v_p(L_n)$ and $2v_p(L_n)$ for its first derivative and half second derivative. The local reason is that the second difference of the scaled numerator is $2a^2N_n^2$, a unit at the chosen prime when $p\nmid a$.

## Simultaneous Hermite–Padé test

[centered](proofs/Pade.lean) proves the exact recurrence for $u_i=1/(8b_i+4A_{i+1})$ and $Y_i=W_i(t)/(2b_i+A_{i+1})$. With $K_i=16(2A_iA_{i+2}-A_{i+1}^2)$,
$$
u_{i+1}=\frac{8A_i u_i^2}{1+K_i u_i^2},\qquad
Y_i^2=(1+K_i u_i^2)Y_{i+1}.
$$
This motivates the formal branch $H(u)$ with constant coefficient 1 and only even powers. [affine_pade](proofs/Pade.lean#L103) proves a relation annihilating the first $4d$ coefficients for $d=2m>0$ and multiplicities $(d,d-1,d,d+1)$ on $1,H,H-uH',u^2H''$. There are $2d+1$ even shifts for $2d$ even constraints. Lean proves the dimension argument for every even input and specializes it to the coefficient recursion. It makes no claim about analytic convergence or the size of the coefficients of a relation.

[The experiment](experiments/pade.py) independently computes $Z(b)=2bG(1/(8b))$ and checks the centered coordinate change over the integers through order 128. With $z=1/(8b)$ and $c=A_1$, $z=u/(1-4cu)$ and $H=(1-4cu)G(z)$. The original components are $1,G,Z'/2,bZ''/2$ with formal derivatives in $b$. Multiplying the shifted columns by $(1-4cu)^{d-1}$ gives invertible basis changes within the four centered blocks for the affine multiplicities.

At $d=2,4,8,12,16,24,32$ on **each** cycle the $4d$-row balanced matrix has rank $4d$ modulo $1000000007$. The affine matrix has rank $4d-1$ and adding the next coefficient restores rank $4d$. The log also records ranks modulo the five selected primes. The observed gain of one coefficient does not supply a global contradiction.

## Local dynamics and outside factors

Write $x_i=b_{8i}$ and $e_p(i,j)=v_p(x_j-x_i)$ for $i<j$. [LocalLaws](proofs/Candidates.lean#L72) packages the following restrictions.

* Every $b_i$ is a unit at every symbol prime, and $x_i^2\mid x_{i+l}-x_i$. For the product $P$ of the regular primes in the table, $k+1$ matching eight-step blocks modulo $P$ are equivalent to $\mathrm{boundary}(r)\,\mathrm{gain}(r)^k\mid x_j-x_i$. The [prefix theorem](proofs/Local.lean#L466) includes shallow congruences.
* At any prime, if $e_p(i,j)>v_p(L_n)+v_p(N_n)$, advancing $n$ steps changes the precision by $v_p(N_n)-v_p(L_n)$. Here $N_n$ starts at $x_i$. [Metric.lean](proofs/Metric.lean) proves this from the secant product.
* For [cycles 0–2](proofs/Branches.lean), the changes at 2 are respectively $-10$ on matched blocks modulo 4, zero after two turns, and $-3$ on matched blocks modulo 16. Cycle 2 is isometric at 23 after five turns. At 17 it either expands on matching blocks or becomes isometric within six turns of a critical visit.
* On [cycle 3](proofs/NewLocal.lean#L130) matching modulo 4 gives a change at 2 of $-5+v_2(C_4)+v_2(C_6)$, where $C_k=b_{8i+k}+b_{8j+k}+A_{k+1}$ and both valuations are at least 2. On [cycle 4](proofs/NewLocal.lean#L104), the changes at 2 and 3 are $-9$ and $-4$ on blocks matching modulo 4 and 9, respectively. From turn 3 onward, $x_i\equiv396\bmod625$ and $x_i\equiv257\bmod2401$. Without further matching, the precision increases by 1 at 5 and 2 at 7 on each turn.

[joint_measure](proofs/Coupled.lean#L373) takes $n\ge512$ and any forbidden list of at most $\lfloor n/4\rfloor$ primes. It produces $i\le\lfloor n/2\rfloor+2+\lfloor n/4\rfloor$ and $T>1$ dividing $x_n-x_i$, coprime to every $b_l$ and every letter, with $x_n^n\le T^{n+1}$. All prime factors of $T$ exceed $n$ and avoid the list. The theorem also supplies polynomial separation at scale $T$ and a bound involving the first mismatched regular block.

## Python search through 120 bits

[search120.py](experiments/search120.py) found **zero survivors** in $0\le b_0<2^{120}$ for both additional words. This is a reproducible computational bound. Lean uses only the smaller bounds in the first table.

| Cycle | Moduli used in the join | Exact hits below $2^{120}$ | Survived replay |
|---|---|---:|---:|
| 3 | $23^{17},5^{26},2^3,3^3,37$ | 334,225 | 0 |
| 4 | $37^{16},2^{40},3^{12},5^2,7$ | 147,990 | 0 |

The [local probe](experiments/residues.py) retains an overestimate of the possible residue classes. At a regular prime, splitting a depth-$e$ window after consuming $k$ digits leaves $h-k\ge e-h$ known digits from a depth-$h$ input. The quadratic remainder vanishes at the join precision. The code checks each slope is a unit and cross-checks three smaller covers by direct digit lifting.

A split CRT join sorts 64-bit projections. Each of the five fractional CRT terms loses less than one grid unit on flooring. Shifting by five and widening the interval by five covers the possible errors, including wraparound. Each hit is reconstructed with arbitrary-precision integers and screened again at precision $p^{36}$ for up to 240 steps. The script fails on any survivor. The search uses Python 3 and NumPy.

## Verification

From this workspace run

```bash
./verify.sh > verify.log 2>&1
```

[verify.sh](verify.sh) checks the pinned upstream source, regenerates the certificate inputs in memory, runs both experiments and checks every local module. [lean-env.sh](lean-env.sh) serializes Lean through `flock /tmp/math-sprint-lean-build.lock lake env lean` in the supplied Formal Conjectures checkout with warnings treated as errors. The supplied reference objects provide the ceiling-42 and global dependencies. The script builds `UnitWindows` and two lane 3 interfaces locally. It writes build products under `.build/`. Set `REBUILD=1` to recheck all these source modules without reusing local stamps.

[The audit](experiments/audit.py) scans all local Lean sources and prints types and axiom dependencies for the named declarations and five imported interfaces. The [verification log](verify.log) records the experiment results and the dependency union. The allowed union is `propext`, `Classical.choice` and `Quot.sound`.
