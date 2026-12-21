# Erdős 282 · Odd greedy cycles

**The conjecture and the exclusion of Liouville parameters remain open.** The Lean results give a uniform rational approximation bound at every dyadic power for all eventually periodic words, and a stronger integer polynomial value bound. They give exact local laws, large divisors avoiding the entire orbit and certified minimum sizes for all three ceiling-35 cycles.

## What the reductions prove

[Reduction.lean](proofs/Reduction.lean) contains `OddGreedy.PowerTest.Windows.thirty_five_measured` and `unrestricted_measured`. The former is an equivalence for rational inputs of odd denominator whose eventual reduced numerators are at most 35. The latter has the exact type of `Erdos282.erdos_282` on the left. Both refine the [reference classification](ref-core-odd/proofs/Triple.lean).

On the three cycles the remaining problem is to exclude `Test (cycle r) t` for `Candidate r hr t`. Each candidate must be transcendental, satisfy the size bounds in the table, and obey both the rational and polynomial bounds below. In the unrestricted case the other branch still starts at a decoded symbol of at least 36, with primitive symbols at least 36 arbitrarily late and all eventual periods divisible by eight. It now also satisfies the polynomial bounds at every occurrence of a bounded symbol, and uniform bounds over all indices if the word is eventually periodic.

| Cycle | Repeated symbols | Certified minimum for $b_0$ | Certified minimum for $t$ |
|---|---|---:|---:|
| [0](proofs/Bound0.lean) | 8, 11, 16, 13, 16, 11, 8, 13 | $2^{42}$ | $2^{43}+10$ |
| [1](proofs/Bound1.lean) | 19, 20, 29, 20, 19, 34, 25, 34 | $2^{42}$ | $2^{43}+19$ |
| [2](proofs/Bound2.lean) | 16, 19, 32, 29, 26, 23, 34, 29 | $2^{50}$ | $2^{51}+18$ |

Here $b_i$ is the explicit integer `witness a t i` from [the power test](ref-synthesis-odd/proofs/IntersectionDecode.lean). The [reference theorem](ref-core-odd/proofs/Global.lean) `test_data` gives the exact chain
$$a_i b_{i+1}=b_i(b_i+a_{i+1}),\qquad
|t^{2^i}/Q_i-2b_i-a_{i+1}|\le1,\qquad Q_0=1,\qquad Q_{i+1}=2a_i Q_i^2.$$
The reductions construct every extra restriction from the test. They assume no additional orbit or approximation conjecture.

## Uniform separation

Put $x=t^{2^n}$. For a word of positive integers with $a_{i+1}<2a_i$, eventual periodicity means that for some $s$ and positive $p$, $a_{i+p}=a_i$ for every $i\ge s$.

* [`test_dyadic_measure`](proofs/Periodic.lean#L231) proves that for each eventually periodic word and each natural $C$ there is a natural $D$ such that every passing $t$, every $n\ge0$, every $p\in\mathbb Z$ and every integer $1\le q\le x^C$ satisfy $|x-p/q|x^D>1$. There is no numerator bound. `cycles_measure` gives one $D$ for all three cycles at once.
* [`bounded_symbol`](proofs/Periodic.lean#L135) works across **all words**, including unbounded and nonperiodic ones. For fixed $K,C,d$ there is one exponent for every occurrence $a_n\le K$. It separates $x$ from each real image $y$ of an element of a number field of degree at most $d$, with both its house and a positive integral clearing denominator at most $x^C$. The number field and embedding may vary. [`algebraic_measure`](proofs/Periodic.lean#L214) specializes this to all indices of an eventually periodic word.
* [`polynomial_symbol` and `polynomial_measure`](proofs/PolynomialValues.lean) give, with the same respective uniformity, for every nonzero integer polynomial $P$ of degree at most $d$ and maximum absolute coefficient at most $x^C$,
  $$|P(x)|x^D>1.$$
  In particular $d=256$ covers simultaneous integer linear forms in $1,x,x^2,x^4,\ldots,x^{256}$. When writing expressions in several powers one must first substitute the powers and check that the resulting single-variable polynomial is nonzero. The powers satisfy exact algebraic relations.

### How the uniformity is obtained

1. [AlgebraicWindows.lean](proofs/AlgebraicWindows.lean) proves $4\,(2^i a_0) Q_i\le b_i$ by bounding the scale from above and the orbit from below using $(4a_0)^{2^i}$. This gives $2^{2^i}\le b_i\le t^{2^i}\le b_i^3$. For an approximant at index $i$, the propagated number $y^{2^k}/Q_{i+k}$ has house and clearing denominator at most $b_{i+k}^{3(C+1)}$.
2. Arbitrarily strong violations produce real approximations that follow the centers for arbitrarily long windows. The $k$th symbol after each start is at most $2^kK$. The ultrafilter selection in `cluster` chooses an alternating limiting word and windows agreeing through $2n+1$ for each $n$. This uses no assumption that the limiting word has a chain.
3. [Alternation.lean](proofs/Alternation.lean) isolates the parity argument in the reference critical-value count. In each window the auxiliary form from the moving expansion has slow integer coefficients. The norm bound is applied in each individual number field before passage to the ultrapower. It forces exact vanishing, contradicting the critical-value count. A finite set of suffixes covers all indices of an eventually periodic word.
4. For the polynomial value bound, if $|P(x)|<\delta^d$, the mean value theorem on both sides of $x$ and continuity give a root of $P$ within $\delta$ or a value of $P'$ smaller than $\delta^{d-1}$ there. Iteration gives a root of a nonzero polynomial of height at most $d!\,x^C$ within $d\delta$. The leading coefficient clears its denominator and the Cauchy bound controls every conjugate. With $E$ from algebraic separation at exponent $C+d!+1$, take $\delta=x^{-(E+d)}$ and $D=(E+d)d+1$.

### Remaining gap for Liouville numbers

[`denominator_band`](proofs/Coupled.lean) proves $|x-p/q|q^{LD}>1$ when $x\le q^L$ and $q\le x^C$. Also, for every integer $q\ge t$, `at_every_height` finds a scale $q\le t^{2^n}\le q^2$ with a uniform polynomial value bound in terms of $q$. This scale may depend on $q$.

For fixed $t$ and $n=0$, the bound $q\le t^C$ covers only finitely many denominators for each fixed $C$. The proof gives no linear bound on $D(C)$. Raising $p/q$ to $2^n$ also raises its denominator to $q^{2^n}$ in lowest terms, so the admissible range still requires $q\le t^C$. A finite irrationality exponent for the fixed real $t$ would require an additional argument. Neither reduction assumes that result.

## Local arithmetic

Write $B_i=b_{8i}$, $\Delta_{ij}=B_j-B_i$ for $i<j$, and $c_k=b_{8i+k}+b_{8j+k}+a_{k+1}$. In [CycleArithmetic.lean](proofs/CycleArithmetic.lean) each $b_i$ divides all later witnesses and is coprime to $L$. The integral telescoping sum for $(L/a_i)b_i$ gives
$$B_{i+\ell}=B_i+B_i^2w,\qquad a_0^2(L/a_0)w\equiv M\ell\pmod {B_i}.$$

| Cycle | $L$ | $M$ | Regular primes | $G$ | $H$ |
|---|---:|---:|---|---:|---:|
| 0 | 2,288 | 19,512 | 11, 13 | 20,449 | 224,939 |
| 1 | 936,700 | 8,042,392 | 5, 17, 19, 29 | 1,890,963,125 | 5,209,603,409,375 |
| 2 | 89,623,456 | 757,005,177 | 13, 19, 29 | 207,727 | 51,308,569 |

A match compares all eight phases modulo the product of the regular primes. [`prefix_iff`](proofs/ExpansionLaw.lean) proves that $k+1$ successive matches occur exactly when $HG^k\mid\Delta_{ij}$. The quadratic difference identity gives $a_k\Delta_{k+1}=c_k\Delta_k$ for the phase differences. Kernel checks rule out critical residues at the regular primes. [`val_turn`](proofs/Ramification.lean) gives the full valuation identity at every prime, including the initial turn. For cycle 0 the [reference](ref-core-odd/proofs/UnitWindows.lean) also incorporates 2 in the code.

### Primes with special behavior

[neutral.py](experiments/neutral.py) independently reproduces the two-digit transitions and checks the critical chords on all 25 stable pairs at 23 and all nine stable pairs on the critical branch at 17. The [short output](experiments/neutral.log) lists each successive image.

* **Cycle 1 at 2.** [`binary_one`](proofs/Binary.lean) gives $v'_2+4=v_2+v_2(c_4)+v_2(c_6)$ on turns matched modulo 4, with both chord valuations at least two. Here $v_p=v_p(\Delta_{ij})$ and $v'_p=v_p(\Delta_{i+1,j+1})$. [`fixed32` and `isometry2`](proofs/Isometry.lean) prove $B_i\equiv13\pmod {32}$ for $i\ge2$ and $v'_2=v_2$ thereafter.
* **Cycle 2 at 2.** Matching all phases modulo 16 gives chord valuations $0,1,0,3,0,3,0,1$. The cumulative losses are $0,4,3,8,5,6,3,4,3$. Thus [`binary_prefix`](proofs/Binary.lean) gives $k+1$ matches exactly when $2^{12+3k}\mid\Delta_{ij}$.
* **Cycle 2 at 23.** [`ramified23`](proofs/Ramification.lean) forces phase 1 to be 7 modulo 23. The critical numerator fixes phases 2 through 5 to $432,140,17,311$ modulo 529. Division at phase 5 gives **19 at phase 6** modulo 23, then 16 at phase 7 and 1 at the next return. For $i\ge1$, $v'_{23}+1=v_{23}+v_{23}(c_1)$. The second digit $u=(B_i\bmod529-1)/23$ evolves by $2u^2-u+3\pmod {23}$. Four images suffice to reach $\{3,8,12,16,18\}$. [`digits_period_three` and `isometry23`](proofs/Isometry.lean) prove repetition after three steps for this digit and exact preservation of 23-adic distance, including at phase 6, for $j>i\ge5$. The supplied [ramification experiment](experiments/ramified.log) reports valuation one for every consecutive difference in its sample. Its heading suggesting strict contraction does not describe the eventual law.
* **Cycle 2 at 17.** For turns matching modulo 17, $v'_{17}+1=v_{17}+v_{17}(c_7)$. The phase-7 residues are among $3,9,15$, and only 9 is critical. [`test_dichotomy17`](proofs/Seventeen.lean) proves that if 9 never occurs, every matched turn loses one digit. If it occurs at turn $s$, the residue persists and all pairs $j>i\ge s+6$ match and satisfy $v'_{17}=v_{17}$. The second digit on that branch evolves by $2u^2+4u+13\pmod {17}$, whose sixth image is $\{3,7,9\}$.

## Coupling the return differences and polynomial values

[`wide_factor`](proofs/OutsidePrimes.lean) and [`test_joint`](proofs/Joint.lean) hold for each of the three cycles. Given any $n\ge512$ and any set of at most $\lfloor n/4\rfloor$ extra primes to avoid, there are $i\le\lfloor n/2\rfloor+3+\lfloor n/4\rfloor$ and $T>1$ dividing $B_n-B_i$. Each prime of $T$ exceeds $n$ and avoids that set. The factor $T$ is coprime to $L$ and every $b_j$, including all future witnesses. If $k$ is the first failed regular match, then
$$B_n^n\le T^{n+1},\qquad B_i+TB_i^2 G^k\le B_n,\qquad HG^k\nmid B_n-B_i.$$
Stripping small primes works because any oversized prime power can occur in the quotients for at most one earlier start. Matching modulo the surviving factor repeats along the orbit. Nested divisibility then prevents that factor from ever acquiring a common prime with a witness. Varying the avoidance set, `test_many_primes` supplies $\lfloor n/4\rfloor+1$ distinct such primes at this endpoint, with possibly different starts.

[`joint_measure`](proofs/Coupled.lean#L82) uses the **same** $T$. For fixed $C,d$ one exponent $E$ works for every passing $t$, endpoint and avoidance set on the given cycle. With $x=t^{2^{8n}}$, every nonzero integer polynomial of degree at most $d$ and height at most $T^C$ satisfies $|P(x)|T^E>1$. Indeed $T\le B_n\le x\le B_n^3\le T^6$.

## Finite exclusion

[Probe.lean](proofs/Probe.lean) uses the identity for the difference of two quadratics. Knowing $b\equiv x\pmod m$ determines $b(b+c)$ modulo $m\gcd(m,2x+c)$. After canceling the gcd with the divisor $a$, every modular inverse used to propagate a residue is checked. Inconclusive transitions retain the class. [CrtEngine.lean](proofs/CrtEngine.lean) proves coverage of all next digits, the CRT merge, and the final replay. [certificates.py](experiments/certificates.py) supplies candidate lists. The kernel checks their coverage and the exclusions with `decide +kernel`.

| Cycle | CRT prime powers | Classes | Below the certified threshold | Replay prime |
|---|---|---:|---:|---:|
| 0 | $2^{17},11^4,13^5$ | 32,768 | 199 | 13 |
| 1 | $2,5^4,17^2,19^2,29^4$ | 8,192 | 434 | 29 |
| 2 | $2^{14},13^3,17,19,23,29^4$ | 16,384 | 98 | 29 |

Each final replay starts at precision $p^{14}$ with at most 112 steps. The parameter inequalities follow from the initial center estimate.

### Separate computation through $2^{120}$

[diagonal.py](experiments/diagonal.py) excludes all $0<b_0<2^{120}$ on an **infinite** chain for cycles 1 and 2. This larger bound is a Python computation. See [diagonal.log](experiments/diagonal.log) for the moduli, exact hit counts and sums.

| Cycle | Prime powers | CRT pairs represented | Hits below $2^{120}$ | Last rejection by probe length |
|---|---|---:|---:|---:|
| 1 | $29^{18},5^{12},17^6,19,2$ | 137,438,953,472 | 3,831 | 26 |
| 2 | $29^{17},13^8,2^{20},17^2,19,23$ | 51,539,607,552 | 115 | 50 |

For the deep 29-adic search, divide the trajectory into blocks ending in one division by 29. Each possible block input is checked before asserting a nonzero slope. The difference identity makes the next digit an affine function with this accumulated slope. The code compares shallow lifts with exhaustive digit enumeration. The smaller prime powers use [residue enumeration](experiments/residues.py). Writing the CRT representative as $(u-v)\bmod M$, sorting the $v$ list allows exact interval queries, including wraparound. Every hit is replayed. The search uses unit conditions on the entire orbit and different depths at different primes. These rejection lengths do not bound all finite prefixes.

## Hankel and simultaneous experiments

The supplied [analysis](experiments/analyze_cycles.py) and [ramification](experiments/check_ramified.py) scripts were inspected first. Their outputs are [analysis.log](experiments/analysis.log) and [ramified.log](experiments/ramified.log). The additional [residue log](experiments/residues.log) records the classes and critical slopes investigated before the Lean checks.

For the series calculation put $z=1/(8b)$ and $G_i(z)=Z_i/(2b)$, where $Z_i$ is the normalized wave. With $a=a_i$ and $c=a_{i+1}$, the formal expansion about $G_i(0)=1$ satisfies
$$G_i(z)^2=(1+8cz)G_{i+1}\left(\frac{8az^2}{1+8cz}\right).$$

[hankel.py](experiments/hankel.py) computes the coefficients $g_j$ of $G_0$ through order 128. Fraction-free elimination gives nonzero determinants of $(g_{i+j+2})_{0\le i,j<n}$ for all $1\le n\le32$ on every cycle. At order 32 the determinants have 6,452, 7,565 and 7,500 bits respectively. Removing the symbol primes leaves 5,347, 5,933 and 6,412 bits.

The simultaneous matrices use the first $10(D+1)$ coefficients of $z^jG_0^m$ for $0\le j\le D$ and $m\in\{0,1,2,4,8,16,32,64,128,256\}$. For $D=1,2,3,5,8,11$ all have full rank modulo both 1,000,000,007 and 1,000,000,009. [hankel.log](experiments/hankel.log) also gives ranks at the symbol primes. The rank losses there do not yield an extra characteristic-zero relation in the tested range. These finite checks give no contradiction to the existence of a passing parameter.

## Reproduction

Run from this directory. The Python scripts use fixed finite depths and modular arithmetic or explicit size checks.

```bash
timeout 60s python3 -B experiments/analyze_cycles.py > experiments/analysis.log
timeout 60s python3 -B experiments/check_ramified.py > experiments/ramified.log
timeout 60s python3 -B experiments/residues.py > experiments/residues.log
timeout 10s python3 -B experiments/neutral.py > experiments/neutral.log
timeout 45s python3 -B experiments/hankel.py > experiments/hankel.log
timeout 240s python3 -Bu experiments/diagonal.py > experiments/diagonal.log
timeout 60s python3 -B experiments/certificates.py --check
./verify.sh > verify.log 2>&1
```

[verify.sh](verify.sh) checks the upstream file against commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, compares the generated certificates, scans the sources and checks the import order. The default build combines the source files in that order in a fresh module, preserving declaration bodies. A second Lean invocation imports it and checks each type and axiom set. Set `VERIFY_SEPARATE=1` to compile each file as a separate module as well. Every invocation uses the specified formal-conjectures project, the shared Lean lock, and warnings as errors.

[lean-env.sh](lean-env.sh) uses `LEAN_PATH` and the existing synthesis objects. Set `CORE_OLEAN_DIR` to a full compiled reference directory to import `UnitWindows` and `Triple` directly. The reference verifier removes its temporary output on exit. In this workspace the existing compiled `Global` chain and `Period` are in the sibling lane 3 build cache. For missing objects the script checks a local support module from the sieve, graph, wide and window sources, the six ceiling certificates, and the restart and reduction proofs. It reuses this cache under the source digest on subsequent runs. Neither reference tree is written to.

### Recorded verification

The [fresh combined build](verify.log#L31) exited successfully with zero warnings. The source scan found zero prohibited constructs. The [audit of all 200 declarations](verify.log#L972) covers 44 theorems, 100 lemmas, 55 definitions and one abbreviation. The union of their axioms is exactly `propext`, `Classical.choice` and `Quot.sound`.

The log gives the full types of the [bounded-symbol theorem](verify.log#L110), [dyadic bound](verify.log#L144), [polynomial measure](verify.log#L208), [23-adic isometry](verify.log#L670), [17-adic dichotomy](verify.log#L745), [certified sizes](verify.log#L835), [joint polynomial and divisor bound](verify.log#L879), [ceiling-35 reduction](verify.log#L944) and [unrestricted reduction](verify.log#L953).
