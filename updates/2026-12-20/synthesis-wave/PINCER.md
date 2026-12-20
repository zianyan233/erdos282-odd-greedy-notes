# Prime powers, excess support and local windows

The exact Lean results below are in the namespace `OddGreedy.Source.Pincer`. They use the reduced numerator and denominator \(a_i/b_i\) after the first \(9+i\) subtractions, so \(a_i=\texttt{OddGreedy.Source.A x i}=\texttt{OddAudit.A x 8 i}\). The observed choice \(d_i\) is the denominator of the difference of consecutive remainders. On a hypothetical infinite trajectory put
\[
 G_n=\prod_{i<n}g_i=\frac{b_0\prod_{i<n}d_i}{b_n},\qquad
 G_n\le 2^n a_0 .
\]
Here \(a_i d_i=b_i+g_i a_{i+1}\), \(b_i d_i=g_i b_{i+1}\) and \(g_i a_{i+1}<2a_i\). In particular \(d_0\ge5\). The theorem `actual` identifies all these observed data on one trajectory. The finite inequalities imply the asymptotic statements by elementary limits. The files prove the finite versions and the termination criteria specified below.

## 1. Counting primes at a moving cutoff

Fix any integer \(Y\ge2\), and take any \(t\) with \(G_n\le 2^{2^t}\). The uniform choice \(2^t\ge n+a_0\) works. Write \(\omega(m)\) for the number of distinct prime divisors and define
\[
 D_i=\{p\mid d_i:\ p\text{ prime},\ p\ge Y\ \text{or}\ v_p(d_i)>v_p(G_n)\}.
\]
In [Pincer.lean](proofs/Pincer.lean), `total` and `bound` give
\[
 \sum_{i<n}|D_i|\le\omega(b_n)+\lfloor\log_Y G_n\rfloor,\qquad
 n+\sum_{i<n}(|D_i|-1)_+
 \le\omega(b_n)+\lfloor\log_Y G_n\rfloor+t+1. \tag{1}
\]

At each \(p\ge Y\), the number of labels containing \(p\) is at most \(v_p(G_n)+\mathbf 1_{p\mid b_n}\) by the source envelope and the exact valuation balance. For \(p<Y\), a counted prime supplies the full prime power in \(b_n\) from a unique label. The sum of cancellation valuations at primes at least \(Y\) is at most \(\lfloor\log_Y G_n\rfloor\). If \(D_i\) is empty then \(d_i\mid G_n\). At indices \(i>t\), the growth estimate \(d_i\ge4\cdot 2^{2^{i-1}}\) rules this out.

Taking \(Y=G_n+1\), `coprime_bonus` gives
\[
 n+\sum_{i\in I}(\omega(d_i)-1)\le\omega(b_n)+t+1
\]
for **any** collection \(I\subseteq[0,n)\) of labels coprime to \(G_n\). Their small primes count too. Taking \(Y=Y_n\to\infty\), `splits` gives
\[
 \#\{i<n:\ d_i\text{ has two distinct prime divisors at least }Y_n\}
 \le \omega(b_n)-n+o(n).
\]
There is no restriction on rises or cancellations. At horizons with \(\omega(b_n)\le4n/3+O(1)\), at least \((2/3-o(1))n\) choices have at most one such large prime. They may contain other primes.

The finite tests `terminate_of_extra` and `terminate_of_splits` conclude eventual zero in the upstream recursion when the corresponding bound fails. The theorem `terminate_of_rate` takes a positive integer \(k\). If at arbitrarily late horizons the number of choices with at least two primes at least \(2^{2k+1}\) exceeds \(\omega(b_n)-n+n/k\), the recursion terminates. In particular, at the \(4n/3+O(1)\) support threshold, any proportion strictly above one third of choices with two prime factors tending to infinity suffices. Nothing is required of the remaining choices.

## 2. Prime-power frequency

Let \(Q_n\) count prime-power choices including primes, \(P_{n,Y}\) count pure choices whose primes all exceed \(Y\) and avoid \(G_n\), and \(M_n=\sum_{i<n}\omega(d_i)\). For \(2^t\ge n+a_0\), set \(e=\pi(Y)+\lfloor\log_Y G_n\rfloor+t+1\). In [PincerPowers.lean](proofs/PincerPowers.lean), `impure_powers` bounds the number of **impure prime powers** by \(e\), and `upstream_sandwich` gives
\[
 n+P_{n,Y}\le\omega(b_n)+Q_n+t+1,\qquad
 Q_n\le P_{n,Y}+e,\qquad
 2n\le M_n+P_{n,Y}+e. \tag{2}
\]
An impure prime power has its whole support in the set of primes at most \(Y\) or dividing \(G_n\). The number of those primes is at most \(\pi(Y)+\lfloor\log_Y G_n\rfloor\). Every such choice after index \(t\) supplies a distinct prime into the terminal denominator by the source count. In the other direction every pure choice with at least two distinct prime factors contributes at least one to the sum in the coprime version of (1). The last bound follows from \(2n\le M_n+Q_n\).

For \(Y=n\), \(e=o(n)\) by the elementary prime-counting bound. Thus along any subsequence with \(\omega(b_n)=n+o(n)\), the sets of prime powers and pure choices differ on only \(o(n)\) indices. On the extremal-purity subsequence \(P_{n,n}/n\to1-\log_3 2\), even without a support hypothesis, the proportion of prime powers is at most \(1-\log_3 2+o(1)\), and the mean prime count is at least \(1+\log_3 2-o(1)\).

These statements leave open the possibility of near-total purity together with a high proportion of prime choices. A prime count per trajectory cannot be inferred from a heuristic distribution of doubly exponential integers.

## 3. A uniform lower density of violations

On a two-edge transition \(O,E,O'\) starting at an odd numerator, the predicate `Pass` asks that both edges satisfy the [mixed rise test](refs/main-odd/proofs/R3Window.lean), namely \(y\le x+3\) or \(y^2<2x^2\). It also asks for \(\omega(OEO')\le3\) if \(E\) is not a power of two and \(O\le2O'\). Define the rank
\[
 R(O)=\max\{0,\lfloor\log_4(2O^2)\rfloor-3\}.
\]
For a block of \(m\) consecutive odd-to-odd transitions, let \(J\) count failures. [PincerWindow.lean](proofs/PincerWindow.lean) proves
\[
 m\le (10+3D)J+3R(O_0)+9. \tag{3}
\]
Here \(D=2\) works unconditionally. If all edges satisfy the mixed rise test, \(D=1\) suffices. In fact `Chain.count` allows any nondecreasing integer count that increases by at least one at each failure and any uniform bound \(D\) on rank increases. The lower densities among transitions are therefore at least **1/16** and **1/13**, respectively. The unrestricted estimate improves the previous [1/25 paper estimate](refs/main-odd/R3_SUPPORT.md). The theorem `terminate_of_few_faults` is a finite upstream criterion counting odd starts among individual edges.

A passing transition cannot increase the rank. Above 11, three consecutive passing transitions force a rank drop. Preserving the rank three times would force all three even centers to be the same power of two. The two intervening odd numbers must each be 1 modulo 4 while summing to 0 modulo 4. Below the threshold, ten passing transitions would keep all eleven odd entries at most 11 and all even entries at most 15. The finite version `Chain.hit` of the [kernel certificate](refs/main-odd/repo-latest/lean/forced_word.lean) then forces a triple containing 13 or 16, both excluded by these bounds and parity. This gives the shorter low-range bound. Inspect the first ten transitions. If they pass, discard the first three with a rank decrease. Otherwise discard through the first failure, using at most ten transitions and at most \(D\) units of rank increase. Induction yields (3).

## 4. Hybrid tests

Let \(w_i=(\#\{p\mid d_i:\ p\text{ prime},\ p\ge Y\}-1)_+\) and \(L=2(10+3D)\). From a fixed onset \(s\), require on each failed odd-to-odd transition completely inside the prefix that \(w_j+w_{j+1}\ge K\), where \(K\ge1\). There is no condition on choices in passing transitions. Define
\[
 H=s+6(R(a_s)+R(a_{s+1}))+20 .
\]
Using \(F(j)=\lfloor K^{-1}\sum_{i<j}w_i\rfloor\) in (3) and allowing for the parity of the start gives
\[
 K n\le L\sum_{i<n}w_i+K H.
\]
Together with (1), every surviving prefix covered by this condition must satisfy
\[
 (L+K)n\le L\big(\omega(b_n)+\lfloor\log_Y (2^n a_0)\rfloor+t+1\big)+K H
 \qquad (2^t\ge n+a_0). \tag{4}
\]

In [PincerHybrid.lean](proofs/PincerHybrid.lean), `terminate_of_large_windows` concludes termination from a single failure of (4), and `terminate_of_hybrid` also works with \(w_i=(|D_i|-1)_+\), \(G_n\) in the log and \(G_n\le2^{2^t}\). In `terminate_of_hybrid_rate`, use the fixed threshold \(Y=2^{2k+1}\) and assume coverage and \(b\,\omega(b_n)\le(a+b)n+C\) simultaneously along arbitrarily late cuts. Then \(K/L>a/b+1/k\) suffices. For example, `terminate_four_thirds` takes \(D=2\), \(K=11\), \(k=97\), \(Y=2^{195}\), and \(a/b=1/3\). With mixed rises \(D=1\), \(K=9\), \(k=79\) suffice at the same support threshold.

An upper bound \(4n/3+O(1)\) is linear. Support above this line, by itself, gives neither a distribution of prime sizes nor any guarantee that failing transitions have the indicated extra factors. The coverage condition in (4) is an additional hypothesis. None of these tests alone settles unrestricted termination.

## 5. Which choices can erase old primes?

For each choice write
\[
 E_j=\{p\mid d_j:\ p\text{ prime},\ \omega(d_j)\ge2,\ p^{v_p(d_j)+1}<a_j\}.
\]
In [PincerLoss.lean](proofs/PincerLoss.lean), `upstream_loss` proves the following finite estimate on a survivor. Suppose \(n\ge a_0+5\), \(2^t\ge n+a_0\), and a later cut \(T\ge n\) satisfies \(a_T\ge a_n+3b_n\). Assume rises are at most three on the steps \(n\le j<T\). Then
\[
 n-(t+1)\le \omega(b_n)\le 3+\left|\bigcup_{n\le j<T}E_j\right|. \tag{5}
\]
The time until the crossing may be much larger than \(n\). This is a lower bound on the number of **distinct primes** on those future choices. One choice can account for several such primes.

To prove the upper bound, suppose \(p\mid b_j\) disappears at step \(j\), so \(p\nmid b_{j+1}\). Valuation balance gives \(v_p(g_j)=v_p(b_j)+v_p(d_j)\). Hence \(p\mid g_j\), and the numerator equation with \(\gcd(a_j,b_j)=1\) gives \(p\mid d_j\). It follows that
\[
 p^{1+v_p(d_j)}\le g_j<a_j\le d_j.
\]
The last inequality follows from the doubly exponential label bound and \(a_j\le 2^j a_0\) for \(j\ge a_0+5\). Thus \(d_j\) has another prime factor. The local theorem `erased` establishes this implication without any rise assumption.

For each pair of distinct primes \(3<p<q\) of \(b_n\), [the shifted CRT construction](refs/main-odd/proofs/R2Budget.lean) supplies \(a_n<z\le a_n+3pq\) with \(p\mid z\), \(q\mid z+1\), \(z\equiv1\pmod3\). If both primes survive up to the first crossing of \(z\), the new numerator can only be \(z+2\). Then the preceding numerator was \(z-1\), making both multiples of three, impossible by the step equation. Therefore at most one prime above three can avoid the union in (5). The lower bound is (1) with \(Y=G_n+1\).

Consequently on a tail with rises at most three, **a fixed finite set containing all late \(E_j\) forces bounded numerators** (`bounded_of_smallParts`). No ceiling on the labels or on their number of distinct prime divisors is needed. In particular a survivor with eventually prime-power choices has bounded numerators (`bounded_of_prime_powers`). As another consequence, the same holds if all sufficiently late choices are a prime power times a uniformly bounded cofactor. Indeed \(d_j/a_j\to\infty\), so the designated prime-power component then exceeds \(a_j\), and only factors of the bounded cofactor can belong to \(E_j\). This last consequence follows on paper. Boundedness alone leaves open termination.

[PressureFirst.lean](proofs/PressureFirst.lean) strengthens (5) by charging simultaneous first losses to the initial height. It obtains at least \(\omega(b_n)-\lfloor\log_2 a_n\rfloor-2\) distinct split steps, and [PressureChoices.lean](proofs/PressureChoices.lean) identifies a large subfamily that also exhibits deep one-step drops. See [PRESSURE.md](PRESSURE.md) for the proof and the distinction between the two time scales.
