# Odd greedy, CRT barriers and prime losses

**OPEN_PARTIAL, 2026-12-19.** Unconditional boundedness under rises at most three remains open. This round proves a termination criterion, a fixed-start obstruction linking both kinds of fall to the same old prime, and power bounds for every fixed additive rise cap. It gives neither a proof of `Erdos282.erdos_282` nor a counterexample.

The main entry point is [BurnJoint.lean](proofs/BurnJoint.lean). It imports the joint results from the earlier round as well. All new declarations below are in `OddGreedy.Burn`. [The build log](verify_burn.log) records 100 named proofs across the 22 new `Burn*.lean` files.

## What the ladder bounds

At shift \(s\ge6\), write \(a_i/b_i\) for the reduced remainder at upstream index \(s+i\), \(d_i\) for the next odd choice and \(g_i\) for the cancellation factor. On survival,
\[
 a_i d_i=b_i+g_i a_{i+1},\qquad b_i d_i=g_i b_{i+1},
 \qquad g_i a_{i+1}<2a_i,\qquad 2\le a_i<b_i .
\]
Consecutive numerators are coprime and have opposite parity.

* The step \(5/13-1/3=2/39\) has \(g=1\) and drops by three. The step \(5/9-1/3=2/9\) has \(g=3\) and leaves more than a third of the input numerator. Both step certificates are in [BurnBarrier.lean](proofs/BurnBarrier.lean). The guaranteed bound for \(g\ge3\) is \(a_{i+1}<2a_i/3\).
* On an uncancelled stretch, all old denominator primes persist and every label contributes fresh prime factors. The ladder controls **net gain**. Oscillations can take many steps. A bound on gain alone gives no bound on the waiting time until the next cancellation.
* If the third smallest prime tends to infinity, two fixed small primes could still remain. The intervals proved below at cap three always contain 3 in their denominators.

Let \(J\) be the rise cap and let \(S\) be a set of distinct primes dividing every denominator from \(n\) through \(T\), with product \(P\).

1. [`gain`](proofs/BurnBarrier.lean) gives \(a_T<a_n+P\) when \(|S|\ge J\). Apply the supplied odd CRT ladder above \(2a_n+P\). Subtract the odd product \(P\) from the odd start and halve it. This gives \(|S|\) consecutive forbidden integers starting in \((a_n,a_n+P]\). No monotonicity or assumption on cancellations is used.
2. [`sharp_gain`](proofs/BurnShift.lean) needs only \(J-1\) primes when all exceed a prime \(t\mid J\). It gives \(a_T<a_n+tP\). Shift the block by fewer than \(t\) periods until its predecessor is divisible by \(t\). A full jump of length \(J\) across the block would have both endpoints divisible by \(t\).
3. [`rich_clean`](proofs/BurnGeneral.lean) applies to every fixed positive \(J\). On any unbounded surviving trace, for arbitrary \(N,Y,k,r\) with \(r>0\), some \(r\) consecutive steps after \(N\) are strictly increasing and uncancelled. Each of the \(r+1\) numerators has at least \(k\) distinct prime factors at least \(Y\). Each denominator has fewer than \(J\) distinct primes up to \(Y\), and every choice factor exceeds \(Y\). The proof reserves a further gain of \(Y^J\), applies the earlier rich-interval construction and reciprocity ascent, and selects a clean subinterval by counting new small primes.

## Termination with no numerator ceiling

[`terminates_of_nearby`](proofs/BurnTerminate.lean) allows an eventual rise cap of three. Fix any radius \(R\ge0\). Test each sufficiently late window \(a_i,\ldots,a_{i+4}\) whose first numerator is odd and whose union of prime supports contains at least five primes. It suffices that **one** choice \(d_j\) with
\[
 i\le j+R,\quad j<i+4+R
\]
has a prime factor \(q\) satisfying
\[
                    6q^2+216+54R\le a_i .
\]
Then the actual recursion with deletions eventually reaches zero. For \(R=0\) the four intervening choices suffice. Thin windows impose no condition. The test includes the previous four-prime termination criterion as the vacuous case.

Here is why it handles both bounded and unbounded survivors.

* Before a first crossing of \(M\), the stretch starting at the last visit to \(3a_j\le2M\) is uncancelled, including the step out of that visit. This follows directly from the strict gap inequality.
* [`wide_peak` and `blocked`](proofs/BurnWide.lean) use the six-step peak test from [FourPeak.lean](proofs/FourPeak.lean) at three successive levels above that visit. The three neighborhoods of labels are disjoint. Choosing a small prime from each would put three distinct primes into the denominator. At least two exceed three, and the two-prime barrier forbids the remaining gain. The level offsets are \(18+3R,42+9R,66+15R\).
* A bounded survivor has a least eventual upper bound \(M\) attained arbitrarily late. [FourWindow.lean](proofs/FourWindow.lean) supplies arbitrarily late wide windows, so the test forces \(M\ge216+54R\). Any late cancellation gives a new visit below two thirds of \(M\), leading to the same contradiction. If cancellations stop, the finite pool of qualifying choice primes is exhausted by freshness.

## What a single old prime forces at cap three

Let \(p\ge300\) divide \(b_n\), with \(3a_n\le2p^2\), and suppose the trajectory later reaches \(p^2\). A disappearance requires \(p^2\mid g_i\) and \(g_i<a_i\), so \(p\) survives up to the first crossing.

[`band_until`](proofs/BurnBand.lean) locates an interval \([l,m]\) before or at that crossing with
\[
  12(a_m-a_l)\ge p^2,\qquad 36(m-l)\ge p^2,\qquad
  3p^2/4-3\le a_j\le 5p^2/6+3 .
\]
The following statements hold together.

* Every denominator contains \(3,p\). Its only prime at most \(p/20\) is 3. Every step from \(l\) through \(m-1\) has \(g_j=1\), and every prime \(q\mid d_j\) satisfies \(q>p/20\) and \(400q^2>a_j\).
* There are at least \(\lfloor p/150\rfloor\) disjoint pairs of steps changing an odd numerator from class 1 to class 2 modulo 3, with a decrease of at least three on one edge. [`double`](proofs/BurnThree.lean) first forces double rises by three in either prescribed class by skipping an odd multiple of \(p\). Two such rises force 3 into the denominator. [`turn`](proofs/BurnTurn.lean) then uses the congruence at the even center.
* [`Band.short`](proofs/BurnConclusion.lean) gives a **fall of at least nine in at most three steps** in every subinterval with gain at least \(12p+26\). [BurnSigns.lean](proofs/BurnSigns.lean) and [BurnNine.lean](proofs/BurnNine.lean) use the neighbors of the turn. For instance, offsets with product 15 force Jacobi symbol \(+1\) modulo 15 at the center. Two centers five apart in classes 1 and 2 have opposite symbols when one has symbol \(+1\). This rules out an isolated drop of five flanked by rises of three in the relevant configuration.
* [`aligned`](proofs/BurnAlign.lean) prescribes the class of a long progression of rich numerators. At a first crossing of an appropriate multiple \(X\) of the ascent period and 3, the preceding value is \(X-1\) or \(X-2\). Align \(X-c\) with \(p\) to force the other value, in class \(c\). A periodic translation of the rich interval makes all the required offsets prime-rich. For fixed length and richness, this costs at most a constant times \(p+1\) in gain, within the quadratic gain available.

[The fixed-start support bound](proofs/BurnUpstream.lean) supplies arbitrarily large eligible \(p\) at arbitrarily late cuts of any unbounded survivor. Consequently boundedness follows if 3 is absent at all sufficiently high late states, if any fixed length of uninterrupted rises by three is excluded there, or if the specified short falls are absent. In particular [`sharp_alternative`](proofs/BurnConclusion.lean) requires either an uncancelled fall of at least five or three consecutive uncancelled falls of exactly three, arbitrarily late and high, with 3 present and choice factors above the stated threshold. These are boundedness results. They leave bounded survival as a separate question.

## Cancellation accounting for every fixed cap

[`first_losses`](proofs/BurnLoss.lean) gives a finite bound with \(J\) the cap. Let \(E\) count steps on which at least one prime \(p\ge Y\) present at the cut \(n\) disappears for the first time since that cut. If \(Y>3\), \(2a_n\le Y^{2J}\) and \(a_T\ge a_n+b_n\), then
\[
 \#\{p\mid b_n:\ p\text{ prime},\ p\ge Y\}\le (J-1)(E+1).
\]
If \(J\) such primes disappeared at once, their product \(P\) would give both \(P^2\mid g_i\) and \(a_i<a_n+P\), contradicting the price bound. Every counted step pays at least \(Y^2\).

For \(J=K+1\ge3\), suppose the surviving numerators are unbounded. For all nonnegative integers \(w,r\) satisfying
\[
      (2^K-1)w<2(w+r),
      \qquad\text{equivalently}\qquad
      \frac{r}{w+r}>1-\frac{2}{2^K-1},
\]
and any fixed positive integer \(C\), there are arbitrarily high, late first losses with
\[
                       C a_{i+1}^{w+r}<a_i^r .
\]
[`upstream_density`](proofs/BurnDensity.lean) gives a linear count in the cut index. Set \(v>4^K w\) and \(n=(2v+1)(K+3)Y\). For every sufficiently large \(Y\), by any later crossing of \(a_n+(K+1)b_n\) there must have been at least \(Y\) such distinct steps since the cut, each with input above \(Y^2\) and an old prime at least \(Y\). This is a count relative to \(n\). The crossing time may be much larger.

The proof deletes from consideration the old primes first lost on qualifying steps. If too many survive that deletion, order them as \(q_i\) and maximize \(q_i^{(2v+1)^{M-i}v^i}\) over the \(M\) indices. The double-exponential height bound puts the maximizer before the last \(K-1\) indices. The next \(K\) entries starting there have product controlled by a geometric sum with ratio \(2+1/v\). The shifted ladder bounds the first loss height in terms of this product, while the loss costs at least \(q_i^2\). The exponent inequality forces a qualifying loss in the remaining set. See [BurnCluster.lean](proofs/BurnCluster.lean) and [BurnPower.lean](proofs/BurnPower.lean).

The threshold is \(1/3\) at cap three and \(13/15\) at cap five. [`bounded_of_loss_floor` and `bounded_five`](proofs/BurnFinal.lean) only test disappearances of sufficiently large primes. For example, at cap five the eventual inequality \(a_i^7\le C a_{i+1}^8\) at those disappearances gives boundedness. The strict exponent inequality does not assert the endpoint.

## The joint theorem and the remaining obstruction

[`joint`](proofs/BurnJoint.lean) uses shift eight for the earlier choice-size estimate. Under the cap of three and unboundedness, fix any progression length \(L\), richness \(k\), trial threshold \(Y\), initial lower bound \(H\), coefficient \(C\) and exponents \(w<2r\). At a common cut \(n\ge Z\ge H\) it gives at least \(Z\) distinct later loss indices matched injectively to primes \(p\ge Z\) of \(b_n\).

For **each matched prime** there is a progression of \(L\) rises by three in class 1, then the short fall, then a progression of \(L\) rises by three in class 2, all in its uncancelled band. Every numerator of each progression has at least \(k\) distinct primes at least \(Y\), the denominator excludes all primes up to \(Y\) except 3, and the choices avoid every prime up to \(Y\). The prime \(p\) persists from the cut through its matched step. That step erases it, pays \(p^2\mid g_i\), satisfies the power-drop inequality, and has a choice with at least two distinct prime factors and \(p^{v_p(d_i)+1}<a_i\). Different primes may have overlapping bands.

The proof leaves room for a succession of these first losses. It gives no upper bound on the elapsed time available to regain height and no contradiction between the two progression classes and the intervening decreases. The proposed deduction of boundedness from long uncancelled runs alone therefore remains incomplete. Finite residue experiments were exploratory and do not supply a premise of any theorem.

## Verification

The standalone [MonotoneLogLog.lean](proofs/MonotoneLogLog.lean) was left unchanged and checked separately. It repeats the common bridge. [verify.py](verify.py) checks the identical prefix against the earlier input and compiles the complete `GeminiLogLog` namespace over `AuditR2` as the generated dependency `BurnLogLog`. This avoids duplicate declarations. The earlier dependency preparation is unchanged.

The locked checker used Lean 4.33.1 in `$FORMAL_CONJECTURES_DIR` at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. It checked the upstream source against the pinned file. The existing local change to `lakefile.toml` was left in place. The open upstream proposition is inspected for its type and is never used as a proof.

The [log](verify_burn.log) starts with a fresh build and records subsequent stages reusing only matching source, dependency and object hashes. The final audit covers 22 dependencies and 51 local modules, with 810 named theorem or lemma reports across compilation units including the shared bridge. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. No proof placeholders or native decision procedures occur in the checked sources. Reproduce in a fresh temporary directory from this workspace with

```bash
export PATH="$HOME/.elan/bin:$PATH"
./verify.sh
```

Every Lean invocation in the checker uses `flock /tmp/math-sprint-lean-build.lock lake env lean`. No upstream changes, pushes or pull requests were made.

## Deep continuation, 2026-12-19

**OPEN_PARTIAL.** The new entry point is [DeepJoint.lean](proofs/DeepJoint.lean), in the namespace `OddGreedy.Deep`. The strongest new result combines an allowance for exceptional rises, a bound on the size of ordinary prime losses, and a count of distinct exceptional losses. There is also a termination test involving only the numerators. The statements use the same upstream shift \(s\ge6\) and the actual recursion with deletions.

### The remaining obstruction

**The estimates still allow the trajectory to recover after every large loss.** Many large primes in one denominator can force many subsequent erasures. The bound below measures the erasures against a common future record. They give no upper bound on the intervening time, so those erasures could be separated by long recoveries. Even with rises at most three, no estimate here rules out that behavior.

There is a separate limitation on any argument based on new records. A bounded oscillating survivor eventually makes no strict records. In particular, [the ceiling-16 reduction](proofs/IntersectionDecode.lean) still requires ruling out the integer trajectory for the eight-cycle. The new termination tests include an explicit way to exclude bounded survival. Neither the intersection question nor unconditional boundedness at cap three is resolved.

### A numerator-only termination test

Put \(M_T=\max_{0\le j\le T} a_j\) and \(\ell(z)=\lfloor\log_2\lfloor\log_2 z\rfloor\rfloor\), where Lean defines the integer base-two logarithm at zero to be zero. In formulas involving division, use natural-number division, including division by zero returning zero.

[`terminates_of_bill`](proofs/DeepTermination.lean) uses natural parameters \(p,w,q,C,F,H,N\) with \(q>0\). Suppose
\[
                  p+w<q\quad\text{or}\quad (p=q,\ w=0).
\]
For all \(i\ge N\), require
\[
 q\,\ell(\lfloor a_i/a_{i+1}\rfloor)\le w\,\ell(a_i)+C .
\]
For \(T\ge N\) with \(a_T>0\), require
\[
 \begin{aligned}
 E_T &= \sum_{i<T}
   \left(\big[q(a_{i+1}-a_i)_+-p\ell(a_i)-C\big]_+
                      +\mathbf 1_{a_{i+1}<a_i}\right),\\
 (E_T+1)^{H+1}&\le F M_T^H .
 \end{aligned}
\]
Then the odd greedy remainder is eventually zero. A decrease costs one unit regardless of its size. The separate quotient inequality controls the size. For example \(p=2,w=1,q=4,H=1\) allows cumulative excess rise and a count of decreases of order \(\sqrt{M_T}\), with the stated quotient test. No bound on the length of the process or the numerator is assumed. If the numerators were bounded, the bill would be bounded, so only finitely many decreases would occur. Alternating parity then forces strict growth.

[`monotone_endpoint` and `monotone_two_endpoint`](proofs/DeepEndpoint.lean) include equality at the slopes excluded by the original [MonotoneLogLog.lean](proofs/MonotoneLogLog.lean). With nondecrease on the shifted tail, **either** eventual inequality suffices for termination.
\[
 a_{i+1}-a_i\le\ell(a_i)+C,\qquad
 a_{i+2}-a_i\le2\ell(a_i)+C\quad\text{for odd }a_i.
\]
The parity restriction applies only to the second inequality. The endpoint proof obtains a permanent prime from a uniform bound per cut on the number of distinct old primes ever lost through any horizon. [`bounded_at_one`](proofs/DeepResults.lean) allows nonmonotone trajectories, bounded downward quotients, and a cumulative allowance on exceptional rises.

### Simultaneous allowances on rises and prime losses

Here is the main [`many_forced` theorem](proofs/DeepAdaptive.lean) and its [boundedness and termination corollaries](proofs/DeepJoint.lean). Let \(D>0\) divide every late denominator on survival, starting at \(N\). Taking \(D=1\) always works. Let \(E_i\) be any nondecreasing natural sequence. It can be chosen independently of the bill above. Use nonnegative integer parameters with \(q>0\) satisfying
\[
             \boxed{\displaystyle
             \frac{p}{2q}\frac{\varphi(D)}{D}+\frac{w}{q}+\frac{u}{q}<1 .}
\]

* For each \(j\ge N+2\) with \(a_j\) odd, there must be an earlier odd \(a_i\), \(i<j\), with
  \[
   q(a_j-a_i)_+\le p\,\ell(M_j)+C+q(E_j-E_i).
  \]
  Every odd target at or below an earlier odd value qualifies automatically. Jumps recovering to those heights are unrestricted.
* Require \((E_T+1)^{H+1}\le F M_T^H\) only when \(T\ge N\) and \(a_T=M_T\). This includes revisits to the maximum.
* For a cut \(n<T\), let \(X(n,T;Z)\) count distinct primes \(y\ge Z\) of \(b_n\) that fail to divide some \(b_j\) with \(n\le j\le T\) and satisfy
  \[
                    q\,\ell(y)>w\,\ell(M_T)+C .
  \]
  This uses the record at the **end** of the interval. A prime counts once even if it subsequently returns.

On an unbounded survivor, for **every** \(Z\) there are \(n\ge\max(N,Z)\) and \(T>n\) with \(a_T=M_T\) and
\[
                      q X(n,T;Z)>u\,\ell(M_T)+C .
\]
Each counted prime has a first erasure \(i\in[n,T)\) with \(y^2\mid g_i\) and \(y\le\lfloor a_i/a_{i+1}\rfloor\). Several primes may be erased on one step. See [`erasure`](proofs/DeepException.lean) and [`loss_floor`](proofs/DeepShield.lean).

Thus the reverse weak inequality at all such cuts and records for any fixed \(Z\) gives boundedness. If there are arbitrarily long runs of nondecreases, it gives termination. The test places no count limit on smaller erased primes. The denominator-free [`bounded_of_steps`](proofs/DeepResults.lean) follows from a one-step rise allowance and the quotient test with \(p+w<q\). To apply the boxed inequality to a one-step allowance, [`of_singles`](proofs/DeepEndpoint.lean) replaces the one-step parameters \(p,C\) by \(2p,2C\) for odd targets.

### The same record also controls wide windows

Let \(B_T=\sum_{i<T}(a_{i+1}-a_i-3)_+\) and \(W_T\) count the odd-start five-numerator windows through \(T\) involving at least five distinct primes. [`joint`](proofs/DeepJoint.lean) needs **no rise or cancellation assumption**. If the numerators are unbounded, fix \(u+w<q\) and any \(F,H,C,r,Z\). Some \(T\ge Z\) with \(a_T=M_T\) satisfies one of the following.

1. \((B_T+1)^{H+1}>F M_T^H\).
2. \(rT\le(58r+1)W_T\) and for some \(Z\le n<T\) we have \(q X(n,T;Z)>u\ell(M_T)+C\).

At cap three the first alternative disappears with \(F=1,H=0\). The specialization `three` therefore gives lower bounds on wide-window density arbitrarily close to \(1/58\) per step and the quantified large-prime erasures at the **same** arbitrarily late records. This uses the unconditional [FourWindow bound](proofs/FourWindow.lean). It does not improve the separate conditional \(1/5\) power-drop exponent in [Unified.lean](proofs/Unified.lean).

### Proof mechanism and audit

The [earlier Theory Report, Theorem A](refs/main-odd/repo-latest/docs/THEORY_REPORT.md) gives the background on crossing arguments with growing cancellations. The new proof works directly with primes of a single reduced denominator. It keeps a cumulative allowance for exceptional advances and can discard an additional set of large disappearing primes.

1. [DeepCRT](proofs/DeepCRT.lean) reuses every prime in \(D\). In \(kD\) positions, at most \(k\varphi(D)\) offsets coprime to \(D\) need individual primes. Doubling and an odd shift turn the covered interval into a block of forbidden odd numerators.
2. [DeepMotion](proofs/DeepMotion.lean) moves the block by \(2P\) per unit of \(E\), where \(P\) is its odd modulus. If the selected primes persist through \(T\) and \(R\) bounds \(P\) and strictly exceeds the prefix heights, induction over earlier odd references gives \(a_T<16R^2(E_T+1)\). At a record the power budget absorbs \(E_T\). [DeepPrefix](proofs/DeepPrefix.lean) independently bounds the pre-cut heights by a polynomial in a scaled cut index.
3. Set \(Q=qD,\ P_0=p\varphi(D)+2uD\), and \(\mathcal T(j)=2^{2^j}\). [DeepSupply](proofs/DeepSupply.lean) applies the fixed-start rank and height bounds. [DeepBand](proofs/DeepBand.lean) maximizes the count of primes below \(\mathcal T(16Qm)\) minus \((16Q-1)m\), after excluding small integers. Comparing the maximizer with a lower index gives \((8P_0+1)m\) primes in
   \[
      [\mathcal T((16wD+2)m),\ \mathcal T(16Qm)).
   \]
4. At the first crossing of \(\mathcal T((16Q+1)m)\), delete the exceptionally large primes already erased. If their count is within the allowance, [`after_deletion`](proofs/DeepException.lean) leaves enough primes to block the permitted advances. [DeepScales](proofs/DeepScales.lean) places the resulting upper bound below the required crossing. The contradiction gives the strict count.

The appended [verification log](verify_burn.log) records **75 new named proofs in 16 Deep modules**. The completed audit covers 22 dependencies and 67 local modules, with 885 theorem or lemma reports. The locked checker used the same pinned upstream checkout, reusing matching verified source, object and dependency hashes. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound` or subsets thereof. The final sources passed the placeholder and native decision checks. The upstream theorem was never used as a proof. No upstream file was changed and nothing was pushed or submitted.
