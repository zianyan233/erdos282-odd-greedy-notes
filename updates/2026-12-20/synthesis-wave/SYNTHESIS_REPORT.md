# Odd greedy synthesis for Erdős 282

**Open.** The main local result proves termination when rises are at most three and each five-term window starting at an odd numerator contains at most four distinct numerator primes in total. A separate fixed-start argument links the support of a reduced denominator to the number of later one-step falls. An explicit real power test reformulates the full conjecture. Under the additive rise cap alone, a surviving sequence could stay bounded or have unbounded numerators with repeated large one-step losses. For the unrestricted conjecture, even the rise cap remains an extra hypothesis.

[Unified.lean](proofs/Unified.lean) is the common Lean entry point. The new termination test for five consecutive numerators is in §4. The joint prime-power, cancellation and crossing tests are in §5. The scope of the formal and paper parts of the infinite intersection is described in §6.

## Common setting and audit

Fix \(x\in\mathbb Q\cap(0,1)\) with odd denominator. The upstream function at index \(t\) gives the remainder after \(t+1\) subtractions, with each used denominator deleted. On failure of eventual zero, fix a remainder index \(s\ge6\). Set
\[
  a_i=\texttt{OddAudit.A}\ x\ s\ i,\qquad b_i=\texttt{OddAudit.B}\ x\ s\ i,
  \qquad d_i=\texttt{OddProjective.label}\ x\ s\ i.
\]
These are absolute reduced numerators, reduced denominators and the actual next choices. The source-counting arguments with a first label of at least five use \(s=8\). On this same trajectory there are odd positive cancellations \(g_i\) satisfying
\[
 a_i d_i=b_i+g_i a_{i+1},\qquad b_i d_i=g_i b_{i+1},\qquad
 0< g_i a_{i+1}<2a_i,\qquad 2\le a_i<b_i.
\]
The [pinned bridge](refs/main-odd/repo-latest/lean/forced_word.lean), [AuditR2](refs/lab-A/proofs/AuditR2.lean) and [UpstreamR2](refs/lab-A/proofs/UpstreamR2.lean) justify the shift, coprimality and label identification. The new [upstream_rounded](proofs/Rounded.lean) uses one cancellation sequence for all horizons. On a zero tail the label definition defaults to one. Every survival argument is applied under failure of eventual zero.

Some distinctions affect the proposed strategy.

* [OddBlock.sharp](refs/lab-A/proofs/HeightR2.lean) concerns positive denominator weights on fixed finite families of subtractions with specified factors. [Odd shadows](refs/lab-D/proofs/Shadows.lean) give terminating starts matching finite data on a surviving prefix. Both allow the start to change with the horizon. They leave room for new state tests or fixed-start arguments.
* The [support bound](refs/lab-D/r2/Support.lean) counts primes of one reduced denominator. Its original index \(s+n+1\) counts subtractions, and its size condition uses the **original** numerator of \(x\). A prime present at one cut can later disappear. Even \(\omega(b_n)>4n/3\) for all large \(n\) is a linear lower bound.
* A prime power includes a prime, and a composite number can have just one distinct prime divisor. Purity through a horizon requires every prime of a label to exceed the cutoff and avoid the entire cancellation product through that horizon. The condition \(g_i=1\) by itself guarantees less.
* The [source theorem](refs/main-odd/proofs/UpstreamSource.lean) proves an asymptotic lower density of \(1-\log_3 2\) for purity at cutoff \(n\). [Rotation](refs/main-odd/proofs/Rotation.lean) verifies the previous one-half estimate under bounded excess rise. The stronger [90% argument](refs/main-odd/R2_PURITY.md) uses a separate finite computation and a paper extension to all heights. This build uses a smaller kernel-checked certificate.
* [R3Window](refs/main-odd/proofs/R3Window.lean) is a conditional termination theorem. [R3Reciprocity](refs/main-odd/proofs/R3Reciprocity.lean) checks a sign obstruction for two centers. The [table of growth thresholds](refs/main-odd/REPORT_20261219_R3.md) concerns caps **imposed** on finite segments with specified numerator support. Those values are not automatic bounds on individual rises. The earlier cube-root result in the same report is a paper proof using the running record.

## 1. Rounded cancellation and the slow-support branch

Let \(\omega\) count distinct prime divisors. At a cut of length \(n\) write
\[
\begin{aligned}
 W_n&=\omega(b_n), & Q_n&=\sum_{i<n}\lfloor\log_3 g_i\rfloor, &
 R_n&=\sum_{i<n}(a_{i+1}-a_i-3)_+,\\
 F_n&=\sum_{i<n}\omega(d_i), & P_n&=\#\{i<n:\omega(d_i)=1\}, &
 S_n&=\sum_{i<n}(\omega(d_i)-2)_+.
\end{aligned}
\]
Here \(P_n\) counts prime powers. In the next formula \(U_{n,Y}\) counts the pure choices. The [rounded estimate](proofs/Rounded.lean) proves simultaneously
\[
\begin{aligned}
 12 Q_n + a_n &\le 3n + a_0 + 3 R_n + 12,\\
 W_0 + F_n &\le W_n+Q_n,\\
 9n + a_n &\le 12(U_{n,Y}+\pi(Y)) + a_0 + 3 R_n + 12 \qquad (Y\ge 8).
\end{aligned}                                                       \tag{1}
\]
At \(Y=n\) the third line gives lower density at least \(3/4\) whenever \(R_n=o(n)\), using \(\pi(n)=o(n)\). This is an asymptotic reading of the finite Lean inequality. The first two lines give the exact necessary condition
\[
 21n + 12(W_0+S_n)+a_n
 \le 12(W_n+P_n)+a_0+3 R_n+12.                                   \tag{2}
\]
Indeed \(F_n+P_n=2n+S_n\). A single strict violation proves termination via `OddSynthesis.terminate_of_power_pressure`.

When rises are at most three and \(W_n\le(4/3+\delta)n+O(1)\), the necessary lower bound is
\[
                P_n-S_n\ge (5/12-\delta)n-O(1).
\]
For instance [terminate_of_two_fifths](proofs/Rounded.lean) allows up to \(2n/5+O(1)\) prime powers at cofinal cuts with \(W_n\le4n/3+O(1)\). The horizons must be common to both estimates. For large excess rises the original [exponential budget](refs/lab-A/proofs/BudgetR2.lean) may still give a stronger test.

### The local estimate

The proof of (1) uses an ordered-pair correction \(0\le f(x,y)\le12\) defined by `rebate` in [Potential.lean](proofs/Potential.lean). For consecutive numerators \(x,y,z\), with cancellations \(g,h\) and first choice \(d\), the two reduced steps imply
\[
 2yg\mid xd^2+ghz,\qquad
 12\lfloor\log_3g\rfloor+y+f(x,y)
 \le x+3+3(y-x-3)_++f(y,z).
\]
For \(x<37\) the certificate scans \(y<2x\), \(g\le(2x-1)/y\) and the analogous bounds on \(z,h\). Only candidate violations need the odd residues of \(d\) modulo \(2yg\). Lean checks both the finite exhaustion and its applicability to the actual steps. For larger \(x\), use \(3^k y<2x\), parity and \(12k\le3^k\) for \(k\ge4\), with the smaller values of \(k\) treated separately. The correction telescopes. This uses no estimate on future labels.

At each individual step the maximum valuation inequality in [Source](refs/main-odd/proofs/Source.lean) implies \(b_{i+1}\mid\operatorname{lcm}(b_i,d_i)\). Applying [OddTrunc.transfer](refs/lab-A/proofs/HeightR2.lean) at level three and [OddBudget.cap_three](refs/lab-A/proofs/BudgetR2.lean) to that step gives
\[
 3^{\omega(b_i)+\omega(d_i)}\le g_i\,3^{\omega(b_{i+1})}.
\]
Rounding before summing gives the second line of (1). The [marked-label count](refs/main-odd/proofs/Rotation.lean) costs at most \(\pi(Y)+Q_n\) and yields the third line.

## 2. A count of one-step losses at high support

For a later crossing \(T\ge n\) with \(a_T\ge a_n+3 b_n\), require \(a_{j+1}\le a_j+3\) on \(n\le j<T\). Count
\[
 D_{n,T}(L,C,v,r)=
 \#\{n\le j<T:L^2<a_j,\ C a_{j+1}^{v+r}<a_j^r\}.
\]
Let \(1\le r\le v\), \(C,M>0\), \(L>3\), \(a_n\le L^2\), \((b_0+1)M\le L\), and choose nonnegative integers \(l,m,k\) with
\[
 C\,2^{v+r}4^v\le M^{2r},\qquad 2^l v^m\le(v+2r)^m,\qquad n\le lk.
\]
[OddGreedy.Pressure.upstream_pressure](proofs/Pressure.lean) gives
\[
 W_n\le L+mk+D_{n,T}(L,C,v,r).                                   \tag{3}
\]

Take distinct primes \(L\le p<q\) dividing \(b_n\). The shifted CRT obstruction from [R2Budget](refs/main-odd/proofs/R2Budget.lean) supplies a height \(z\) with \(a_n<z\le a_n+3pq\), \(p\mid z\), \(q\mid z+1\) and \(3\mid z+2\). If both primes were still present at the first crossing of \(z\), the new numerator could only be \(z+2\), requiring a jump from \(z-1\). Both would be divisible by three. Therefore before that crossing at least one prime was lost and its square divided some \(g_j\) with \(a_j<4pq\).

For this loss, \(p^2\le g_j<a_j\). If \(a_j^r\le C a_{j+1}^{v+r}\), the gap and scale inequalities give
\[
 p^{v+2r}\le M^{2r}q^v.                                           \tag{4}
\]
When (4) fails, the same loss is counted by \(D_{n,T}\), and \(g_j<a_j<4pq<p^4\) since \(r\le v\). Associate a prime \(w\) to a drop when it disappears from the denominator at that step and \(w^2\mid g_j<w^4\). Two distinct such primes at the same step would force the product of their squares to divide \(g_j\), an impossibility. Thus the number of associated primes is at most the number of **distinct steps** in \(D_{n,T}\).

The remaining primes at least \(L\) satisfy (4) pairwise. Consequently for consecutive primes in that set, \(q/M\ge (p/M)^{1+2r/v}\). The first is at least \((b_0+1)M\) and all are below \((b_0+1)^{2^n}\), by the elementary height recurrence. A chain of \(mk+1\) primes would violate the upper bound. [PressureCore.lean](proofs/PressureCore.lean) proves this with integer powers. Adding at most \(L\) smaller primes proves (3).

### From a future crossing to asymptotic restrictions

Assume now that all rises are at most three and the numerators are unbounded. Every cut has a later crossing as above. For any positive integer \(C\) there are arbitrarily late \(j\) with arbitrarily large **input** \(a_j\) and
\[
                   C a_{j+1}^{v+r}<a_j^r .
\]
The following table gives the hypotheses for different exponents. All counts use common cofinal cuts, meaning cuts at arbitrarily large indices.

| Extra assumption | Exponent \(r/(v+r)\) | Slope \(m/l\) | Theorems |
| --- | --- | --- | --- |
| None | \(1/3<r/(v+r)\le1/2\) | \(2v/(2v+1)\) | [from_rank and returns](proofs/PressureReturns.lean) |
| \(3W_n\ge4n\) cofinally | \(51/200\) | \(109/82\) | [from_fast and fast_returns](proofs/PressureReturns.lean) |
| \(30F_n\ge59n\) cofinally | \(1/5\) | \(12/7\) | [many_fifths and fifth_returns](proofs/LabelReturns.lean) |

In the first row, the support theorem gives \(s+n+1\le W_n+t+11\) when \(s+n+49+x.\mathrm{num}\le 2^t\). Choose \(n=4(2v+1)L\) and \(t=L\) for all sufficiently large \(L\). Then (3) forces at least \(L\) drops. In the second and third rows take \(L=\lfloor n/1000\rfloor\) for large \(n\). The counts are at least \(n/350\) and \(n/1000\), respectively. The finite Lean theorems include all largeness conditions. These lower bounds are relative to the length of the **preceding prefix**. The time \(T-n\) until crossing can be far larger than \(n\).

In the first row the exponent is strictly larger than one third. The loss must occur in a single step from a high input. The earlier cube-root result compares an output to the running record and permits losses spread over many steps. The later rows improve the exponent under extra arithmetic hypotheses. For example, with the third row's label count, if \(a_j\le C a_{j+1}^5\) for all sufficiently late and sufficiently high inputs, [bounded_of_few_powers](proofs/LabelReturns.lean) proves boundedness. The bound does not by itself imply termination.

### Removing the support count entirely

[OddSynthesis.coupled](proofs/Synthesis.lean) inserts (3) into (2), giving
\[
 21n+12(W_0+S_n)+a_n\le
 12(L+mk+P_n+D_{n,T}) + a_0+3R_n+12.                             \tag{5}
\]
This yields the bound used in the third row because \(30F_n\ge59n\) is equivalent to \(30P_n\le n+30S_n\). For the fifth-root exponent at \(C=1\), the same file's `terminate_of_fifth` gives a finite upstream test for a violation of the specialized bound. In (5) the rise cap only applies **after** the cut, with earlier excess rises explicitly counted.

The [moving-cutoff count](proofs/Pincer.lean) gives another substitution. At shift eight let \(J_{n,Y}\) count choices with two distinct prime factors at least \(Y>1\). For \(n+a_0\le2^t\), [split_drops](proofs/Synthesis.lean) proves
\[
 J_{n,Y}\le 9n/10+L+19+D_{n,T}(L,1,9,2)
       +\lfloor\log_Y(2^n a_0)\rfloor+t+1,
\]
assuming \((b_0+1)256\le L\), \(a_n\le L^2\), and the crossing and rise conditions for (3). There is no excess-rise term. When \(Y\to\infty\), \(L=o(n)\), and \(t=O(\log n)\), a proportion exceeding 90% by a fixed positive margin forces linearly many drops with exponent \(2/11\).

## 3. Prime powers, local exceptions and reciprocity

The [detailed counts](PINCER.md) include several results with no additive rise cap. To connect the notation, the prime-power count there is \(Q_n\), denoted \(P_n\) here. Write \(G_n=\prod_{i<n}g_i\). For every surviving trajectory at shift eight and cutoff \(Y=n\), these estimates are consequences of [Pincer.lean](proofs/Pincer.lean) and [PincerPowers.lean](proofs/PincerPowers.lean).
\[
\begin{aligned}
 n+\sum_{i<n,\ \gcd(d_i,G_n)=1}(\omega(d_i)-1)&\le W_n+O(\log n),\\
 J_{n,n}&\le W_n-n+o(n),\\
 U_{n,n}+n-W_n-O(\log n)&\le P_n\le U_{n,n}+o(n).
\end{aligned}
\]
For example, if \(W_n=n+o(n)\), prime powers and pure choices agree up to \(o(n)\) exceptions. If \(W_n\le4n/3+O(1)\), then at least \((2/3-o(1))n\) choices have **at most one distinct prime at least \(n\)**. A small prime factor can distinguish this property from being a prime power. The heuristics for independent random integers give no proof that a positive fraction of the choices in this recurrence have two large prime factors. A bound excluding high prime-power frequency on every surviving orbit remains missing.

[PincerLoss.lean](proofs/PincerLoss.lean) gives a separate restriction on choices that can erase a prime. Write
\[
 E_j=\{p\text{ prime}:p\mid d_j,\ \omega(d_j)\ge2,\ p^{v_p(d_j)+1}<a_j\}.
\]
With \(n\ge a_0+5\), \(2^t\ge n+a_0\), and a later crossing as in (3), `upstream_loss` proves
\[
 n-(t+1)\le W_n\le3+\#\bigcup_{n\le j<T}E_j .
\]
Each prime erased from the denominator must satisfy this small-prime-power test at some later choice. One choice can erase several primes. If a fixed finite set contains all sufficiently late \(E_j\), the numerators must be bounded under the rise cap of three. This includes eventual prime powers via `bounded_of_prime_powers`. It leaves open whether prime powers can have density one with a sparse exceptional set.

### Testing the sieve heuristic

There is a quantitative obstruction to using the local divisibility densities of random odd integers. At shift eight let \(H_p(n)=\#\{i<n:p\mid d_i\}\). For any finite set of primes \(S\), even one depending on the horizon, put
\[
 Z_n(S)=\sum_{p\in S}\lfloor\log_3 p\rfloor\,(H_p(n)-1)_+ .
\]
[OddGreedy.Unified.sieve_bound](proofs/Unified.lean) proves the two inequalities
\[
 Z_n(S)\le\lfloor\log_3(2^n a_0)\rfloor,\qquad
 12 Z_n(S)+a_n\le3n+a_0+3R_n+12 .
\]
Indeed [the source multiplicity bound](refs/main-odd/proofs/Aggregate.lean) gives \((H_p-1)_+\le v_p(G_n)\). Weight by the integer logarithm of each prime. Summing over primes gives at most \(\lfloor\log_3 G_n\rfloor\), and expanding the valuations step by step gives the second bound via the rounded estimate.

For \(S=\{3,5,7\}\) the sum of the three proposed random divisibility frequencies is \(71/105\), strictly above \(\log_3 2\). So even **without a rise restriction** all three frequencies \(H_p(n)=n/p+o(n)\) cannot hold simultaneously. Under \(R_n=o(n)\), the single modulus three already fails since \(H_3(n)\le n/4+o(n)\). A Brun or Selberg argument would need orbit-specific local densities and error bounds. These inequalities alone give no upper bound on the number of prime powers with large prime base.

### Distinct later choices, including simultaneous erasures

[PressureFirst.lean](proofs/PressureFirst.lean) strengthens the union estimate to a bound for the number of distinct steps. Under the hypotheses of `upstream_loss`, set \(h=\lfloor\log_2 a_n\rfloor\). Then `upstream_power_interval` gives
\[
 \#\{j\in[n,T):\omega(d_j)\ge2\}
   \ge W_n-h-2\ge n-h-t-3,\qquad F_T\ge F_n+T-h-t-3.
\]
Only first disappearances of the original primes are tracked. If \(m\ge2\) of them disappear together, their squares and the two-prime crossing bound give \(2^m a_{j+1}\le a_k\) for **every** \(n\le k\le j\). Repeating this at successive simultaneous losses bounds the total number of such primes by \(h\). All the remaining losses occur at distinct times. The count is \(n-O(\log n)\) under an eventual rise cap when \(t\) is minimal. It does not give a positive limiting fraction of the interval \([n,T)\).

A second estimate comes from the [matching](proofs/Pressure.lean) behind (3). At shift eight with \(n\ge a_0+5\), all but \(L+mk\) primes \(p\) of \(b_n\) can be matched to distinct steps \(j\) counted by \(D_{n,T}\), with
\[
 p\ge L,\quad \omega(d_j)\ge2,\quad v_p(d_j)=v_p(b_j)=1,\quad
 p^2<a_j,\quad p\nmid b_{j+1}.
\]
Indeed \(p^2\mid g_j<p^4\), and divisibility by \(p^2\) of either \(b_j\) or \(d_j\) would force it in both. Their product equals \(g_j b_{j+1}\) and \(p\nmid b_{j+1}\). At \(v=r=1\) the rate \(2^{84}\le3^{53}\) gives at least \(367n/1000\) matched steps for any fixed \(C\) and sufficiently large \(n\) under the rise cap. [PressureChoices.lean](proofs/PressureChoices.lean) gives the precise constants. In particular, eventual choices each either a prime power or a powerful number force bounded numerators under eventual rises at most three. The proof even allows a fixed finite set of primes to have exponent one in the second class. See [PRESSURE.md](PRESSURE.md) for the quantitative statements, proof and time scales.

### Other local obstructions

[PincerWindow.lean](proofs/PincerWindow.lean) counts failures of the three-prime test on transitions from an odd numerator through an even one to the next odd numerator. Each of the two edges \(x\to y\) must meet \(y\le x+3\) or \(y^2<2x^2\). For the transition \(u,e,v\), when \(e\) is not a power of two and \(u\le2v\), the test also requires \(\omega(uev)\le3\). At least \(1/16\) of transitions in lower density must fail. This increases to \(1/13\) when all edges meet the mixed rise condition. [PincerHybrid.lean](proofs/PincerHybrid.lean) combines this with the large-prime count. For instance, at arbitrarily late cuts with \(3W_n\le4n+O(1)\), take a fixed starting offset and require that every failing transition in the remaining prefix supply at least eleven total extra distinct primes of size at least \(2^{195}\). The excess above the first is counted separately on each of its two choices. This implies termination, even without restricting rises. These are conditional statements. A failure of the local test does not by itself imply the extra-prime hypothesis.

A different consequence of quadratic reciprocity uses windows that can be far apart. In [ReciprocalDensity.lean](proofs/ReciprocalDensity.lean) take two families \(I,J\) of two-step windows before the cut. Windows within each family share no edges. For each \(i\in I,j\in J\), require

* \(4\mid a_{i+1}\),
* every prime of \(a_i a_{i+2}\) divides \(a_{j+1}\),
* every prime of \(a_j a_{j+2}\) divides \(a_{i+1}\).

The two centers cannot both have cancellation one on both edges. This is the exact [R3 reciprocity obstruction](refs/main-odd/proofs/R3Reciprocity.lean). If the first family has such a clean window, every window in the second family pays for a cancellation. Otherwise every window in the first family does. Hence \(\min(\#I,\#J)\le Q_n\). If \(12\min(\#I,\#J)+a_n>3n+a_0+3R_n+12\), theorem `terminate_of_reciprocity` gives the upstream conclusion. The families can overlap in edges across sides.

## 4. Four numerator primes on five-term windows starting at odd numerators

The main new local criterion is [OddGreedy.Four.terminate_of_four](proofs/FourWindow.lean). Fix any shift \(s\ge6\). Suppose for every \(i\ge0\)
\[
 a_{i+1}\le a_i+3,\qquad
 a_i\text{ odd}\implies \#\bigcup_{j=0}^4\{p\text{ prime}:p\mid a_{i+j}\}\le4
\]
on the positive tail under consideration. Then the upstream recursion terminates. There is no bound on numerator size and the sets of primes may change from window to window. No counts of label factors or denominator primes are assumed.

There is a stronger finite result. Let \(V_n\) count starts \(i\) with \(i+4\le n\), odd \(a_i\), and at least five distinct primes across the five numerators. Even with **unrestricted rises**, [OddGreedy.Four.bound](proofs/FourWindow.lean) proves
\[
                 n\le 3a_0+30+58V_n+42R_n.                        \tag{6}
\]
A single strict violation gives termination via `terminate_of_few`. Under \(R_n=o(n)\) a survivor has at least \(1/29-o(1)\) of the eligible odd-start windows containing five or more primes, since adjacent numerators alternate parity. The four-prime condition can therefore fail on a small fraction of windows and still permit a termination proof. See [FOUR.md](FOUR.md) for the explicit count. Its symbol `W_n` denotes the window count \(V_n\) here.

The key exclusion in [FourPeak.lean](proofs/FourPeak.lean) looks at an odd numerator \(M\ge15\) maximal among the odd numerators of the last seven entries, including itself. The proof uses two ranges.

* For \(15\le M\le130\), [FourLow.lean](proofs/FourLow.lean) kernel-checks a backward search of depth six using parity, coprimality, the two-step divisibility, the rise cap, the four-prime hypothesis at the two odd starting positions and the alternating-pattern exclusion below. For the prime count, the search only tests divisors from a verified list of primes. This relaxation suffices because every genuine window passes that filter.
* For \(M>130\), the rise cap keeps all six preceding steps close enough to force cancellation one. [FourCore.lean](proofs/FourCore.lean) shows that three nearby odd numerators in the relevant configurations must have the first equal to the third. Otherwise pairwise coprimality and the four-prime constraint force both even centers to be multiples of sixteen, contradicting the two-step congruences. Applying this twice gives the odd subsequence \(m,M,m,M\), where \(M=m+2\) or \(m+6\).

For the last contradiction write \(E,F\) for the even centers on the two rises. [FourSign.lean](proofs/FourSign.lean) transports Jacobi signs through the intervening even and odd vertices to get
\[
 \left(\frac{F/2}{m}\right)=-\left(\frac{E/2}{m}\right)\ne0 .
\]
In particular \(E\ne F\), ruling out \(M=m+6\). When \(M=m+2\), both centers lie in \(\{m-1,m+1,m+3\}\). Either endpoint choice forces that center to be \(2\bmod 12\), by the square congruence and reciprocity.

[FourAlt.lean](proofs/FourAlt.lean) finishes with just six cancellation-free steps. If \(m\equiv3\pmod{12}\), the denominator at the second \(m\) is nonzero modulo three. Across either two-step transfer with odd endpoints \(0,2\) or \(2,0\bmod 3\), a nonzero final denominator equals the starting denominator modulo three. This follows by substituting the step equations in \(\mathbb F_3\). Applying it twice gives \(E\equiv F\pmod3\), hence equality among the three candidates. The only remaining case is \(m\equiv11\pmod{12}\). Here \(E,F\in\{m+1,m+3\}\) and both Jacobi symbols with numerators \(E,F\) and denominator \(m\) equal one. Multiplying the displayed sign relation by the Jacobi symbol of two gives a contradiction.

Consequently, under the four-prime and rise assumptions, every odd numerator above 13 late enough in the tail must be strictly smaller than some odd numerator one, two or three odd positions earlier. Repeated descent of these sliding maxima gives eventual odd ceiling 13. Then every even numerator is eventually at most 16. The [forced word](refs/main-odd/repo-latest/lean/forced_word.lean) would contain a rise from 11 to 16, contradicting the rise cap. The finite version [escape_local](proofs/FourEscape.lean) finds an odd numerator at least 15 in any 24 consecutive entries satisfying the rise cap on the 23 intervening steps. This proof avoids the need to settle the infinite integer intersection.

### A restriction for unbounded tails with any fixed additive rise cap

[RichRuns.lean](proofs/RichRuns.lean) separates the issue of boundedness from the exclusion of a bounded orbit. If \(a_{i+1}\le a_i+w\) for a fixed \(w\) and the numerators are unbounded, then for any \(N,Y,k,r\) there is an \(i\ge N\) such that

* each of \(a_i,\ldots,a_{i+r}\) has at least \(k\) distinct prime factors at least \(Y\),
* all \(r\) intervening cancellations are one.

Thus even **one numerator with fewer than \(k\) such primes in every sufficiently late block of length \(r+1\)** suffices for boundedness, by `bounded_of_frequent_sparse`. This concerns the numerators and gives no direct count of primes of the choices.

To see the construction, take \(W=wr+w+1\). Form \(W\) consecutive integers starting at \(m\) above an arbitrarily large threshold. Shift the whole interval by \(P=\prod_{j<W}(m+j)^2\). Each entry \(u\) becomes \(u(1+P/u)\), with a new factor larger than one and coprime to \(u\). Iterate \(k+Y\) times. In the resulting interval starting at \(m'\), every entry has at least \(k\) primes at least \(Y\). The first crossing of \(m'+wr\) and the preceding \(r\) steps lie inside the interval by the rise cap. Taking \(m'>2W\) forces all these steps to have cancellation one.

## 5. A single Lean entry point and a stronger fifth-root test

[Unified.lean](proofs/Unified.lean) imports all the synthesis modules together. For the joint statement fix shift eight. Require the crossing and rise conditions of §2, \(n\ge a_0+5\), \(C\ge1\), \(a_n\le L^2\), \(128C(b_0+1)\le L\), \(Y>1\) and \(G_n\le2^{2^t}\).

Let \(D^*\) count **only** steps \(j\in[n,T)\) with \(a_j>L^2\), \(C a_{j+1}^5<a_j\) and a prime \(p\ge L\) of \(b_n\) satisfying
\[
 \omega(d_j)\ge2,\quad v_p(d_j)=v_p(b_j)=1,\quad
 p^2<a_j,\quad p\nmid b_{j+1}.
\]
Write \(E\) for the moving-cutoff bonus from [PINCER.md](PINCER.md) §1, the sum of the counts above the first prime kept at each choice. The theorem **cap_eq** shows that on survival
\[
 W_n=\min\left\{W_n,\
 (T-n)-(P_T-P_n)+\lfloor\log_2 a_n\rfloor+2,\
 L+53(\lfloor n/31\rfloor+1)+D^*\right\}.
\]
The second entry comes from first disappearances. The third uses the matching with \((v,r,m,\ell)=(4,1,53,31)\), since \(2^{31}4^{53}\le6^{53}\). Denote the displayed minimum by \(H\), truncating any natural subtraction at zero. [OddGreedy.Unified.terminate](proofs/Unified.lean) proves the exact upstream conclusion if **any one** of the following fails at a common crossing.

1. The four-prime inequality (6).
2. The rounded budget (2) with \(H\) substituted for \(W_n\).
3. The source inequality \(n+E\le H+\lfloor\log_Y G_n\rfloor+t+1\).

The individual tests remain available with their own weaker prerequisites. For example (6) does not need any crossing.

The rate \(53/31\) sharpens the last row of the table in §2. It suffices that
\[
             25P_n\le n+25S_n
             \quad\Longleftrightarrow\quad 25F_n\ge49n
\]
at arbitrarily late cuts. Under eventual rises at most three, unbounded numerators would give at least \(n/10000\) marked steps at each sufficiently late such crossing, for any fixed \(C\) and \(L=\lfloor n/10000\rfloor\). The exact threshold in **many_marked** allows \(R_n\le L\) and requires \(L\ge\max(40000,a_0,128C(b_0+1))\). The positive margin is \(7/4-1/25-53/31=1/3100\).

In particular **bounded_of_quota** gives boundedness if the fifth-root lower bound \(a_j\le C a_{j+1}^5\) holds only when \(j\) is late and a choice with two or more distinct prime divisors has a sufficiently large prime \(p\) with \(v_p(d_j)=1\) and \(p^2<a_j\). Here both the rise cap and the condition \(25F_n\ge49n\) at arbitrarily late cuts are in force.

## 6. The infinite intersection

The prescribed cycle \((8,11,16,13,16,11,8,13)^\infty\) already violates the additive rise cap of three. On this cycle the known extra label factor at one phase gives a support lower bound of slope \(9/8\), below the proposed split at \(4/3\). A lower bound on primes of products of differences need not count primes of a reduced denominator. Neither fact alone supplies a contradiction.

The [intersection report](INTERSECTION.md) instead gives an equivalent approximation problem for the single integer and extends it to nonperiodic words. To avoid confusion with reduced numerators, denote arbitrary word symbols by \(u_i>0\), where \(u_{i+1}<2u_i\). For a nonnegative real \(t\), set
\[
 L_i=2^iu_0,\quad q_0=1,\quad q_{i+1}=2u_i q_i^2,\quad
 Z_i=t^{2^i}/q_i,\quad K_i=2u_i u_{i+2}-u_{i+1}^2 .
\]
For every \(i\) look for an odd integer \(b\ge128L_i^3\) with \(u_i\mid b+u_{i+1}\) and
\[
            |Z_i^2-K_i-(2b+u_{i+1})^2|\le1 .
\]
These individual tests force successive witnesses to obey the exact denominator recurrence. In the other direction a compact intersection gives one common \(t\). The unrestricted reduction uses unreduced numerators and denominators, absorbing cancellations into the common multiplier. The greedy condition and deletion of choices are checked in [IntersectionUpstream.lean](proofs/IntersectionUpstream.lean).

[IntersectionDecode.lean](proofs/IntersectionDecode.lean) uses \(Y_i=\lfloor Z_i+1/2\rfloor\) and \(u_{i+1}=2u_i-(Y_i\bmod 2u_i)\). Hence for fixed \(t\) it suffices to test the sequences computed from each initial \(u_0\le\lfloor t\rfloor\). The tests on each sequence still extend to infinity. Theorem `unrestricted_explicit` equates the **type** of the exact upstream conjecture with the nonexistence of passing data. Theorem `sixteen_explicit` does the same at eventual ceiling 16 using the single prescribed cycle.

[Hits.no_small_denominator](proofs/IntersectionNew.lean) excludes \(q Z_i\in\mathbb Z\) for \(1\le q\le L_i\). The stronger claim that every passing \(t\) is transcendental is a **paper proof**. It constructs auxiliary polynomials with small heights under algebraicity of \(t\), then propagates an identity by a resultant bound. The prior [distinct critical images](refs/main-odd/proofs/IntersectionCritical.lean) and the new [finite branch count](proofs/IntersectionBranch.lean) treat the critical values. The latter assumes the divisibility identity and polynomials controlling exceptional fibers. Constructing the identity and exceptional polynomials with the required degrees, as well as the algebraic-number height estimates, remains outside Lean. A real parameter associated with an integer path can be transcendental, so excluding algebraic parameters does not settle the intersection.

## Verification

Run `bash verify.sh` from this workspace. [verify.py](verify.py) creates a temporary build directory, pins and checks the upstream target and the prior forced-word source against git, records SHA256 digests and compiles the imported proof sources and every file in [proofs/](proofs/). Each invocation uses `flock /tmp/math-sprint-lean-build.lock lake env lean` from the supplied formal-conjectures checkout. The upstream revision is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Lean 4.33.1. The checkout's pre-existing `lakefile.toml` modification registers two OMA libraries. The target file matches the requested commit byte for byte.

To share declarations across workspaces, the verifier imports the common fresh-tail bridge once and retains the full `OddAudit` namespace. It concatenates Lab D's Shadows and Support modules and exposes four formerly private lemmas from R3Window in a generated copy. Their proofs are unchanged. The supplied [verify.log](verify.log) is a staged build. Later stages reuse earlier checked outputs only when the source digest, object digest and import digests match. Running the script normally starts fresh.

The final check covers **21 dependency modules and 28 new modules**, with **638 named theorem and lemma reports**, including 256 in the new modules and 382 in the dependencies. Only `propext`, `Classical.choice` and `Quot.sound` occur as axioms. The verifier rejects proof placeholders and native decision procedures in the compiled source set. The open upstream theorem is queried for its type and supplies no proof. The supplementary arguments explicitly labeled as paper proofs are outside this count.
