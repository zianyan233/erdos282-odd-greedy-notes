# Erdős 282 · odd greedy

**The conjecture remains open.** Round 2 excludes algebraic parameters for every word. It classifies the possible tails through ceiling 35 and gives new necessary conditions on the original eight-cycle. No counterexample was found.

## Unconditional reduction

[Global.lean](proofs/Global.lean) proves the following theorem in `OddGreedy.PowerTest`.

```lean
theorem test_transcendental {a : ℕ → ℕ} {t : ℝ}
    (ha : Word a) (ht : Test a t) : Transcendental ℚ t
```

The only word conditions are positivity and $a_{i+1}<2a_i$. The result covers unbounded and nonperiodic words, every eventually periodic word and all rotations of the three cycles below. `no_test_algebraic` gives the exclusion form. `test_wave_transcendental` applies at every index and `test_power_irrational` applies to every positive integer power. `unrestricted_transcendental` restricts the entire decoded search to transcendental parameters.

[Triple.lean](proofs/Triple.lean) proves `unrestricted_round_two`. The exact type of `Erdos282.erdos_282` is equivalent to excluding both possibilities below. The proof uses only the statement of the upstream conjecture.

1. A transcendental $t$ passes [the independent power test](ref-synthesis-odd/proofs/IntersectionDecode.lean) on one of the three fixed words.
2. A transcendental $t$ and an integer $36\le k\le\lfloor t\rfloor$ give a decoded word $a$ via `symbols t k`, and `Test a t` holds. Its first two symbols are coprime, its reduced symbols reach at least 36 arbitrarily late, and every eventual period is divisible by eight.

Here $u_i=a_i/\gcd(a_i,a_{i+1})$ is `primitiveSymbol a i`. The [Round 1 restart lemma](proofs/Exclusion.lean) divides a suffix and its initial wave by the adjacent gcd, preserving the reduced symbols. Restarting at a large reduced symbol gives the lower bound on $k$. If eventually $u_i\le35$, the certified classification applies to the reduced rational recursion, including deletion of previously used denominators.

## Why the global exclusion works

Write $Q_0=1$, $Q_{i+1}=2a_iQ_i^2$ and $Z_i=t^{2^i}/Q_i$. The lemma `test_data` shows that the explicitly decoded integers $b_i$ form a chain with $a_i b_{i+1}=b_i(b_i+a_{i+1})$ and $|Z_i-2b_i-a_{i+1}|\le1$. The proof combines the branch argument of [INTERSECTION.md](ref-synthesis-odd/INTERSECTION.md) with a field of varying coefficients. It works in characteristic zero over an algebraic closure. The dyadic valuation distinguishes critical values without any bound on the letters.

1. [Growth.lean](proofs/Growth.lean) uses Mathlib's ultrapower of the reals. Put $H=[2^n]$ and call $x$ slow if $|x|\le H^k$ for some ordinary natural $k$. The field $F$ consists of ratios of slow integer sequences, viewed in the ultrapower. Each shifted letter $[a_{n+s}]$ lies in $F$. The lower bound $b_n\ge2(2^na_0)2^{2^n}$ implies that $X_s=[b_{n+s}]$ and $Y_s=[Z_{n+s}]$ exceed every slow element. Both are transcendental over $F$.
2. [Expansion.lean](proofs/Expansion.lean) expands $Y_s/(2X_s)$ to arbitrary finite order in $X_s^{-1}$. It uses successive squaring and a root expansion about one. Linear dependence of truncated monomials and a common denominator give a nonzero form $P_s$ with slow integral coefficients and bidegree at most $(N,N)$, where $N=r+4$. The product $X_s^{rN+1}P_s(X_s,Y_s)$ is slow.
3. [Norm.lean](proofs/Norm.lean) uses $4(2^ia_0)Q_i\le(4a_0)^{2^i}$. If $t$ is algebraic, clearing denominators in $\mathbb Q(t)$ and bounding the conjugates in the field norm gives one $r$ for all shifts. A nonzero value would violate the integral norm lower bound. Thus $P_s(X_s,Y_s)=0$ in the ultrapower for each $s$.
4. [Curves.lean](proofs/Curves.lean) and [BranchCount.lean](proofs/BranchCount.lean) extract irreducible input and output equations $A,D$. Over a block the maps are $X\mapsto P(X)$ and $Y\mapsto cY^d$. Irreducibility forces $A\mid D(P(X),cY^d)$. Except over the roots of $E=\operatorname{lc}_Y(A)A(X,0)\operatorname{Res}_Y(A,A_X)$, an input critical point of $P$ lifts to a point of $A$ with $Y\ne0$ and $A_X\ne0$. Differentiation in both variables forces the critical value to be a root of $\operatorname{Res}_Y(D,D_Y)$. The Sylvester determinant bounds the number of different critical values by $\deg E+2N^2$, independently of block length.
5. [CriticalValues.lean](proofs/CriticalValues.lean) gives at least $m$ distinct critical values in $2m$ steps. The odd denominator equations force alternating parity. Each even $a_j$ contributes $-a_{j+1}^2/(4a_j)$ of dyadic valuation below $-2$. Subsequent maps send a negative valuation $v$ to $2v-v_2(a_i)$ and preserve strict separation from the values introduced later. These rational inequalities give distinct elements after passage to the ultrapower.
6. [Global.lean](proofs/Global.lean) fixes $A$ first and chooses $m=\deg E+2N^2+1$. The two counts contradict each other. This proves the all-word result in one argument, including the periodic cases for which the original proof used dyadic Mahler theory.

## Three cycles at ceilings 34 and 35

| `OddGreedy.Wide.cycle` | Repeating symbols | Maximum |
|---|---|---:|
| 0 | 8, 11, 16, 13, 16, 11, 8, 13 | 16 |
| 1 | 19, 20, 29, 20, 19, 34, 25, 34 | 34 |
| 2 | 16, 19, 32, 29, 26, 23, 34, 29 | 34 |

[Wide.lean](proofs/Wide.lean) extends the cancellation and residue checks and verifies the transition rule for tagged phases. [Pass1](proofs/Pass1.lean) through [Pass6](proofs/Pass6.lean) check 21 refinements from 734 initial labels to 24 windows of length 22. `Wide.rotations` checks the entire final graph, including all 24 distinct codes and one successor per vertex. `Wide.Trace.exact_cycle` proves that after a shift the reduced numerators equal one of the displayed sequences and the cancellation factors are all one.

`forced_thirty_four` and `forced_thirty_five` give the shift and the exact denominator equations for the original recursion. `three_explicit` and `three_transcendental` give both directions of the reduction for $34\le B\le35$, with named instances `thirty_four_transcendental` and `thirty_five_transcendental`. The converse starts a genuine nonterminating rational recursion from any passing parameter. `test_cycle_transcendental` applies the global theorem to each word. The graph classifies candidates. Existence of any infinite integer orbit satisfying the test remains open.

## Restrictions on a transcendental parameter for cycle 0

All the following results in [UnitWindows.lean](proofs/UnitWindows.lean) apply to the actual witnesses of `Test word t`. Write $b_i$ for these witnesses, $B_i=b_{8i}$ for the returns and $G=2^{10}11^2 13^2=20{,}939{,}776$. The [integral return orbit beginning at 3533](ref-synthesis-odd/refs/main-odd/repo-latest/lean/r2_integral.lean) fails the odd-choice condition at its third step. The arguments below use the full sequence of phases.

### Local residues and large divisors

* `Outside.unit` proves $\gcd(b_i,2288)=1$ at every index. Denominators divide all later denominators and consecutive letters are coprime. `LocalGain.regular` uses a kernel-checked eight-step residue calculation to show that $2b_{8i+j}+a_{j+1}$ is a unit at 11 and 13 for each phase $0\le j<8$. At phase 6 the check at 11 needs the second digit.
* Say two turns match if their eight phase values agree modulo $572=4\cdot11\cdot13$. For $i<j$ and $k\ge1$, `LocalGain.prefix_iff` proves the exact criterion
  $$\text{the next }k\text{ turns at }i,j\text{ match}\quad\Longleftrightarrow\quad 88G^k\mid B_j-B_i.$$
  The proof factors the difference of each pair of quadratics. The odd-indexed phases contribute exactly one factor of 2 each on matching turns. The difference after $k$ matched turns times $G^k$ equals the initial difference times a unit at all three primes. The residue condition at phase 7 gives the extra factor 88. In particular `test_mismatch` gives a finite first mismatch for every pair of distinct returns.
* `Outside.turns` telescopes the changes of $2288b_i/a_i$. For every lag $r$ there is an integer $W$ with
  $$286(B_{i+r}-B_i)=B_i^2 W,\qquad 64W\equiv19512r\pmod{B_i}.$$
  This gives the square divisor $B_i^2$. For several lags ending at the same $n$, a given prime can contribute an oversized prime power to at most one $W$ because that power would divide the difference of two smaller starts times 286. A factor of the return difference coprime to $2288B_i$ remains coprime to **every** denominator by periodicity modulo that factor and nested divisibility.
* `Outside.test_outside` gives a fixed finite list of power-of-two lags for any prescribed prime cutoff $P$ and exponent $m$. At every sufficiently late endpoint one lag yields a divisor $T$ prime to the orbit with all primes above $P$ and $B_n^m\le T^{m+1}$.

The coupled result `LocalGain.test_joint` holds for **every $n\ge512$** and any chosen set of at most $\lfloor n/4\rfloor$ additional primes. There is an $i\le\lfloor n/2\rfloor+1+\lfloor n/4\rfloor$ and a divisor $T>1$ of $B_n-B_i$ coprime to 2288 and every $b_\ell$. Every prime of $T$ exceeds $n$ and avoids the chosen set. With $k$ the first mismatch of the two sequences of turns,
$$B_n^n\le T^{n+1},\qquad B_i+T B_i^2G^k\le B_n,\qquad 88G^{k+1}\nmid B_n-B_i.$$
Consequently `LocalGain.test_many_primes` supplies $\lfloor n/4\rfloor+1$ distinct primes above $n$ that divide differences at this endpoint and never divide the orbit. The starting index may vary with the prime.

### Rational approximation to the powers of the parameter

`RationalWindows.test_dyadic_measure` gives a restriction on $t$ alone. For each $C\in\mathbb N$ there is a single $D$ such that, for **every** passing $t$ and every $n\ge0$, the number $x=t^{2^n}$ satisfies the following bound for all $p\in\mathbb Z$ and $1\le q\le x^C$.
$$|x-p/q|\,x^D>1.$$

For the normalized waves, `test_wave_measure` gives $|Z_{8i}-p/q|\,B_i^{2\cdot2^N}>1$ for every $i\ge0$ and $1\le q\le B_i^C$, with $N$ depending only on $C$. The proof of `finite_window` argues by contradiction from arbitrarily long intervals of real powers starting at such rationals and staying within 18 of the centers $2b_{8i+j}$. Reindexing these windows produces a pair in the same ultrapower used for global transcendence. At step $j$ after a return, $q^{2^j}Q_j\le b_{8i+j}^{2C+2}$. This bound uses $B_i\ge286$ and holds from the first return. Clearing these denominators in the auxiliary forms forces exact vanishing by integrality, contradicting the same critical-value count. A power difference estimate gives the normalized bound. Since $Q_j\le b_j^5$, clearing the wave scale gives the pure power bound at return times. Raising a rational approximation to the power $2^{8(\lfloor n/8\rfloor+1)-n}\le256$ transfers it to arbitrary $n$.

These bounds are uniform in the indicated indices and rational approximations. The proof does not compute $N$ or $D$. The local and size restrictions do not yet contradict each other, so exclusion of transcendental parameters on this cycle remains open.

## Round 1 results retained

### Exact ceiling reduction through 33

[Ceiling.lean](proofs/Ceiling.lean) proves `ceiling_explicit`. For **each** $16≤B≤33$, termination for every rational $0<x<1$ of odd denominator with eventual reduced numerator at most $B$ is equivalent to $∀t,¬\mathrm{Test}(\mathrm{word},t)$. Named instances are `thirty_one_explicit` and `thirty_three_explicit`.

For any infinite reduced trace in $[2,33]$, `Trace.exact_cycle` gives a shift with $u_{s+i}=\mathrm{word}(i)$ and $g_{s+i}=1$ for all $i$. For the original recursion with deletion, `forced_thirty_three` supplies the cycle and exact denominator equations. No uniform entry time is claimed.

[Sieve.lean](proofs/Sieve.lean) uses $g\mid d^2$ for cancellation $g$ and choice $d$. Writing $d=hk$ for the least $h>0$ with $g\mid h^2$ gives integral residue formulas even at primes dividing $g$. [Graph.lean](proofs/Graph.lean) checks every transition of overlapping windows. Each drops rank, fails a necessary test, or preserves rank and extends to the next graph. Ranks eventually stabilize. Six generated files verify 21 refinements from 640 labels to eight windows. The reference `Run.tail` and `forced_word` finish the identification. The [prior computational result](ref-synthesis-odd/refs/main-odd/repo-latest/docs/THEORY_REPORT_R2.md) already described the 33 and 34 thresholds.

### Global period obstruction

[Period.lean](proofs/Period.lean) proves `test_period_eight` and `no_test_of_period_not_dvd_eight`. **Every eventual period** of any passing `Word`, even unreduced, is divisible by eight. Adjacent gcds divide their successors, hence are constant on a periodic tail. After dividing out the common factor each triple $A,B,C$ satisfies $2B\mid Ad^2+C$ for some odd $d$. The dyadic congruence and quadratic reciprocity force the Jacobi symbol $(2B/A)$ at odd vertices to reverse sign every four steps.

### Original eight-cycle transcendence proof

`test_word_transcendental` and `no_test_word_algebraic` exclude every algebraic parameter. All waves are transcendental and every positive integral power of $t$ is irrational. In `ceiling_transcendental` only transcendental parameters remain. The independent Round 1 proof uses Mahler’s method on the eight-cycle.

1. Put $B_i=b_{8i}$, $s_i=256^i$, $D=Q_8$ and $z=t^{255}/D>1$. Then $Z_{8i}^{255}/D=z^{s_i}$. [Series.lean](proofs/Series.lean) and [Waves.lean](proofs/Waves.lean) approximate $Z_{8i}/(2B_i)$ to every finite order by rational polynomials in $1/B_i$, using exact squaring, the centered error and successive square roots.
2. For fixed $m>0$, $w=0$ or $1$ and any integer $r>1$, linear dependence gives a nonzero integral polynomial $H$ of bidegree at most $(N,N)$ with $|H((z^m)^{s_i}-w,B_i)|<r^{-Ns_i}$ eventually. If $z$ belongs to a number field, choose $r$ using the degree, a denominator, conjugate sizes and $t$. Clearing denominators and taking the field norm forces eventual exact vanishing. Both estimates are in [Auxiliary.lean](proofs/Auxiliary.lean).
3. Embed that field in the algebraic closure of the dyadic numbers. Use $m=1,w=0$ for a nonunit and reverse the coefficient order when its dyadic norm exceeds one. For a unit, [Divisor.lean](proofs/Divisor.lean) finds a positive power close to one. Take $w=1$ and use repeated squaring. In each case the transformed first coordinate tends to zero through nonzero values. The lowest nonzero coefficient polynomial evaluated at $B_i$ must tend to zero dyadically.
4. [Dyadic.lean](proofs/Dyadic.lean) proves that for every $k≥34$ there are arbitrarily late pairs of returns equal modulo $2^k$ and distinct modulo $2^{k+32}$. [Spread.lean](proofs/Spread.lean) uses compactness to rule out convergence to zero of any nonzero polynomial on these returns, even with dyadic integer coefficients. This contradicts step 3.

For transcendental $t$, step 2 gives small values but the field norm argument no longer forces an identity.

## Computational checks outside Lean

### Finite exclusion for all real parameters

[diagonal.py](experiments/diagonal.py) excludes every positive starting denominator $b_0<2^{112}$ on an infinite eight-cycle. Since the initial square test gives $t^2≥(2b_0+11)^2+134$, a passing real would have $t>2^{113}+11$.

Each $b_i$ divides all later denominators, so a surviving chain is a unit at 2, 11 and 13 throughout. The [local residue counts](ref-synthesis-odd/refs/main-odd/repo-latest/docs/THEORY_REPORT.md) can be used at different depths. The run used 64 classes modulo $2^{20}$, $2^{23}$ classes modulo $11^{16}$ and $2^{22}$ classes modulo $13^{22}$. The odd-prime search lifts one digit at a time by the quadratic difference identity. It checks every next digit before discarding a singular class.

Write the CRT solution as $C_{11}-T$ modulo the product, where $T$ negates the other two contributions. For $X=2^{112}$ every hit has $C_{11}$ in $[T,T+X)$ modulo that product. The bit filter checks every intersecting bin of width $X$ and permits false positives. Exact replay reduced 159 shortlisted entries to 78 integers, with sum `194045828466284771556928677119476022`. All failed a required test by step 30. This does **not** bound the length of arbitrary finite prefixes starting below $X$. The filters require survival at different depths.

### Finite prefixes on the two additional cycles

[certificate.py](experiments/certificate.py) with argument `34` leaves 24 rotations at window length 25, with every cancellation factor equal to one. Both extra cycles have arbitrarily long finite integer prefixes. The checks in [local.py](experiments/local.py) are separate from Lean.

| Repeating symbols | Start residue at 2 | Image after one turn | Initial bits for 512 steps |
|---|---:|---:|---:|
| 8,11,16,13,16,11,8,13 | 13 mod 8192 | 5 mod 8 | 1600 |
| 19,20,29,20,19,34,25,34 | 13 mod 32 | 13 mod 32 | 2029 |
| 16,19,32,29,26,23,34,29 | 637 mod 4096 | 125 mod 512 | 1948 |

* For the dyadic check, let $f(x)=x(x+c)/a$, $s=v_2(2x+c)$ and $q=v_2(a)$. For input precision $k>s$ the image of the ball about $x$ modulo $2^k$ is the full ball about $f(x)$ modulo $2^{k+s-q}$. Adding $2^j$ for $j≥k$ toggles exactly the next undetermined bit. Each displayed final ball contains the starting ball. The script checks all intermediate precisions and verifies that every output is odd.
* For odd primes, split at divisions by the prime. The final equation $b(b+c)-ay=0$ for prescribed output $y$ is independent of $y$ modulo the prime. Simple roots lift in every block except at 23 on the last cycle. There every input congruent to 19 modulo 23 at phase 6 returns to that class eight steps later, as checked on all 23 lifts modulo 529.

Combining finite precisions by CRT and taking a large representative gives a legal integer prefix. Whether a **single** integer works for all lengths remains open. Finite local obstructions alone therefore cannot establish unique collapse at 34.

## Verification and reproduction

The [clean build](verify.log#L69) exited 0. All 33 modules compiled with zero warnings. The 17 original modules are unchanged and all 219 original theorem and lemma names remain in the audit. Round 2 adds 16 modules and 342 declarations. The [final audit](verify.log#L2288) covers all 561 theorems and lemmas. The source scan found no forbidden proof constructs. The axiom union was exactly `propext`, `Classical.choice` and `Quot.sound`.

The log includes the exact types and dependencies of the [all-word theorem](verify.log#L1842), [24 rotations](verify.log#L1877), [unrestricted reduction](verify.log#L1937), [coupled return bound](verify.log#L2184) and [uniform power bound](verify.log#L2282).

Run `./verify.sh > verify.log 2>&1`. The script checks the upstream source against commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, uses the read-only reference objects in `ref-synthesis-odd/.lean`, and builds all local modules in a fresh temporary directory under `proofs`. Every Lean invocation uses the shared lock and treats warnings as errors. The audit scans all the source files, checks the type of each theorem and lemma, and verifies its axiom dependencies against `propext`, `Classical.choice` and `Quot.sound`.

Run `python3 -B experiments/certificate.py --check` and `python3 -B experiments/ceiling35.py --check` with NetworkX to compare both sets of six generated modules in memory. Both comparisons passed. The Lean kernel checks each certificate independently of Python. The separate scripts `python3 -B experiments/local.py` and `python3 -B experiments/diagonal.py` reproduce the earlier finite experiments.
