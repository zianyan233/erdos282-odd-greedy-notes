# Erdős 282, Round 2

**Both questions remain open in this work.** The closest approach to a disproof is a pair of elementary divisibility tests on a single infinite integer sequence. The strongest exclusion proved without an extra hypothesis is that a nontrivial prime power can never be the defect at the last positive cut for \(0<x\le 1/2\) with squarefree reduced denominator. The other two results are a finite parametrization of squarefree-denominator four-term stops for each first root and a bound on the number of distinct denominator primes along positive odd trajectories.

[Status and verification](STATUS_R2.md) gives the file index. The statements below use the [pinned upstream recursion](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/282.lean). Its index \(i\) reports the remainder after \(i+1\) subtractions. All numerical samples are identified separately from the Lean statements.

## 1. Exactly what the defect measures

A [`Recycling.Cut`](proofs/Recycling.lean) after \(i\) choices has sum \(S\), root LCM \(B\), last root \(k\) and the remaining allowed set. It starts with \(S=0,B=1,k=0\). A step enters the next cut only if its remainder is strictly positive. For a positive input the subtraction giving zero lies outside this sequence of cuts.

For the set \(V\) of roots already used, [`Inert.roots`, `clear` and `formula`](r2/Inert.lean) give
\[
 W=B^2S=\sum_{n\in V}(B/n)^2\in\mathbb N,\qquad
 D=\operatorname{den}\big((S+1/B^2)B\big)=\frac{B}{\gcd(B,W+1)}.
\]
This verifies the proposed expression including the extra 1. If \(p^e\parallel B\), the terms with \(v_p(n)<e\) vanish even modulo \(p^2\). If there is exactly one remaining term and \(p\equiv3\bmod 4\), then \(1+(B/n)^2\) is a unit modulo \(p\). **The full power \(p^e\) divides \(D\)** by `unique_max`. No assumption about future choices is used. The same arithmetic applies to a finite completed sum when evaluated at its own LCM.

The proposed converse about primes larger than \(C\) has a quantifier problem. The congruences for those primes are necessary for \(D\le C\). Smaller primes can still carry large powers, and the product matters for a particular bound. For \(C=3\) take \(x=1/9^2+1/9^4\). Every positive cut uses only the prime 3, yet the first defect is 9. The family in `small_prime` uses \(9\) replaced by \(3^{e+1}\). This varies the input. It does not exhibit an infinite trajectory supported on a fixed set of primes.

At a step with new root \(c\), put \(L=\operatorname{lcm}(B,c)\). Then
\[
 W'=(L/B)^2W+(L/c)^2 .
\]
Every increase of the maximum exponent at an inert prime, meaning a prime \(3\bmod 4\), forces its new power into the next defect. For 2 one can lose a factor of 2. Thus `historical`, `inert_budget` and `dyadic_budget` bound **all earlier records** even after they disappear from the current defect. At any prime, `full_charge` gives \(p^e\mid D\) or \(p^{2e}\mid\operatorname{den}S\) for \(p^e\mid B\). See the [detailed arithmetic](experiments_r2/inert.md).

At a stop, write \(q=\operatorname{den}x\) and \(x=S+1/N^2\). If \(q\) is squarefree, `last_squarefree` and `penultimate` give
\[
 N\mid B,\qquad q\mid B,\qquad T=B/N,\qquad
 D=\frac{B}{\gcd(B,T^2-1)},\qquad T\mid D .
\]
On replacing \(S\) by the completed \(x\), the denominator becomes \(B\). These two evaluations can be very different. The value at the completed sum cannot establish unboundedness along positive cuts.

## 2. Why every nontrivial prime power fails at a stop

The following result holds for **arbitrary length**. It uses the squarefree assumption and \(x\le1/2\).

> [`OMA.NoPower.no_power`](r2/NoPower.lean). Given a cut with \(x-S>0\), if the upstream remainder at index \(i\) is zero and \(p\) is prime with \(p^e>1\), then \(D\ne p^e\).

Here is the proof with the intermediate bounds that remain useful for mixed defects.

1. For \(D>1\), \(T>1\) and \(B/D\mid T^2-1\). Hence \(N<DT\le D^2\). Write \(j,k,N\) for the last three roots when present, and \(L\) for the LCM before \(k\). If \(p\mid T\), every \(p^e\mid B\) already divides \(L\). Otherwise an increased exponent at \(k\) leaves only \((B/k)^2\) nonzero modulo \(p\) in \(B^2x\), contrary to \(q\mid B\). See [`Spread.early` and `final_size`](r2/Spread.lean).
2. In the actual greedy recursion, consecutive roots \(j,k\) with \(j\ge39\) satisfy \(25j^3<52k^2\) by [`Audit.gap`](r2/Audit.lean). This includes the early effects of deletion. For \(D=P w\), \(P=p^e\), either \(p\mid T\) and \(P\le j\), or \(T\mid w\) and \(P\le k\) when \(P>1\). The first case gives two growth inequalities before \(N\), the second a smaller bound \(N<Dw\). The result is
   \[
          P<39w^8 .
   \]
   For \(p\equiv3\bmod4\) and \(P\ge39\), two squares summing to zero modulo \(p\) must both vanish. This pushes the required occurrence one root earlier. The sharper disjunction in `inert_spread` is
   \[
     P^5<39w^8\quad\text{or}\quad 25^{19}P^{11}<52^{19}w^{16}.
   \]
3. Suppose now \(D=P>1\). Then \(P<39,\ p\mid T,\ P\mid L,\ P\le j<k\). In particular these earlier roots exist. Put \(G=B/P\). Since \(G\mid T^2-1\), \(p\nmid G\). The weaker gap \(j^3<4k^2\) for \(j\ge6\) implies \(j<2P\). Indeed if \(j\ge2P\) and \(P\ge3\), then \((2P)^9\le j^9<4^5N^4<4^5P^8\), which is impossible. The case \(P=2\) conflicts with \(P\le j<k<N<P^2\). See `gap4` and `narrow`.
4. Every root before \(k\) is below \(2P\). Exactly one is divisible by \(P\), namely \(P\) itself. Thus its part of the cleared sum, including all earlier roots through \(j\), has the form \(G^2+p^2z\). With \(b=B/k\), clearing the entire input gives
   \[
        P\mid G^2+p^2z+b^2+T^2 .
   \]
   Reduction modulo \(p\) first shows \(p\nmid b\). From \(PG=kb\) obtain \(k=Py\) and \(G=yb\). Consequently \(p\mid y^2+1\) and, if \(e\ge2\), \(p^2\mid y^2+1\). This is the step where the modulus \(p^2\) improves on the single-prime test. See `single`, `detail`, `arith` and `extract`.
5. We have \(y\ge2,\ y^3<4P\) and \(25y^3<52P\) when \(Py\ge39\). Thus \(y\le5\). The finite table in `table` and `force_five` leaves only \(P=5,\ k=10\). Then \(N\ge16\), \(T=5\), \(B=5N\), and \(N\mid24\), so \(N=24,\ B=120\). Now \(8\mid L\) since \(8\nmid10\), forcing \(j\ge8\). This violates \(j^3<4\cdot10^2\). The contradiction is `five_impossible`.

**What survives.** [`NoPower.remaining`](r2/NoPower.lean) and the [exact Python replay](experiments_r2/gate.txt) verify \(3/10\) with roots \(2,5,10\) and \(D=1\), and \(1237/4930\) with roots \(2,34,145,2465\) and \(D=4930=2\cdot5\cdot17\cdot29\). Both inputs have squarefree denominators. A proof that \(1/2\) never stops needs information beyond this exclusion.

There is also a test without squarefreeness. Write \(H/K=B(x-S)-1/B\) in lowest terms with signed \(H\). In general \(K\mid qD\). [`Audit.inverse`](r2/Audit.lean) detects stopping exactly by finding positive \(a,c,N\) with
\[
 N>k,\qquad ac=K^2,\quad aN=KB,\quad cB=KN,\quad a-c=HN .
\]
For \(N\ne B\), \(|H|N+1\le K^2\) and \(|H|B+K\le K^3\). Both bounds are sharp on \(157/720\). The theorem `terminal_power` for \(x\le1/2\) forces a prime-power \(K\) to be below 39 or to divide a nonsquarefree input denominator. The [audit](experiments_r2/audit.md) discusses why one must distinguish \(D\) and \(K\).

## 3. A single infinite sequence that tests the square conjecture

The arithmetic in [`Gate.lean`](r2/Gate.lean) and the exact starting prefix in [`Half.lean`](r2/Half.lean) give two separate sufficient conditions. One targets \(1/2\) itself. The other allows finitely many exceptional indices and targets the universal statement. Both conditions are **unproved**.

After taking \(2,3,4,5,6,11\) as roots at \(1/2\), the LCM is 660 and the remainder is \(151/660^2\). Start with \((a,L)=(151,660)\). At each index set
\[
 r=\frac{a}{L^2},\quad
 k=1+\left\lfloor\sqrt{\left\lfloor L^2/a\right\rfloor}\right\rfloor,\quad
 g=\gcd(L,k),\quad u=L/g,\quad v=k/g .
\]
Advance by
\[
          (a',L')=(a v^2-u^2,Lv).
\]
Then \(L'=\operatorname{lcm}(L,k)\) and \(r'=r-1/k^2>0\). The new roots are strictly increasing. This sequence rounds **strictly** above the threshold even at equality. It continues through possible ordinary stopping points. The use of strict rounding follows the [other lab's strict-orbit approach](../wsl-creative-B-sq-inverse-series/proofs/StrictOrbit.lean). Here the normalization retains the actual root LCM, and the necessary tests use only the current state. The proof builds its own recurrence and replay from the pinned definition.

Call an index a hit if \(r'=1/N^2\) for an integer \(N>0\). The first strict digit is 54 and the initial reciprocal threshold is strictly below 54. If there are no hits, the ordinary choices agree forever. If the hits are merely finite, the ordinary orbit starting from a sufficiently late \(r_i\) agrees forever. Each \(r_i\) is a rational in the first admissible window, since \(0<r_i\le1/16\). This distinction is essential.

### The residue and the gcd

Compute before taking the step
\[
 H=\gcd(L^2,g^2a),\qquad
 \delta=v^2-(u^2\bmod v^2).
\]
The residue convention gives \(\delta=v^2\) when \(v^2\mid u^2\). It is the smallest **positive** integer congruent to \(-u^2\pmod{v^2}\).

At a hit the following conditions all hold.

* \(\delta\le H\).
* There is a positive \(T\mid L\) with \(T^2\mid H,\ \gcd(T,v)=1,\ v^2\mid u^2+T^2\). This is `Candidate`.
* \(G=\gcd(u^2,a)\) is a square \(h^2\). Write \(u=hU\). There must be a positive divisor \(t\mid g\) with \(\gcd(U,t)=1\) and
  \[
                       v^2\mid U^2+t^2 .
  \]
  This is `Sieve`. Here \(h\) and \(U\) are forced. Only the divisors of \(g\) need to be searched.

For the proof observe that \(a'N^2=(Lv)^2\), so \(a'=T^2\). Since \(\gcd(u,v)=1\), the recurrence gives \(\gcd(a',v)=1\), hence \(T\mid L\). Multiplying \(a'+u^2=av^2\) by \(g^2\) shows \(a'\mid g^2a\), so \(\delta\le a'\le H\). Finally \(h=\gcd(u,T)\) satisfies
\[
  \gcd(u^2,a)=\gcd(u^2,av^2)=\gcd(u^2,T^2)=h^2.
\]
Cancel \(h^2\) from the divisibility by \(v^2\). With \(t=T/h\), \(T\mid gu\) and \(\gcd(t,U)=1\) give \(t\mid g\). These arguments are verified by `coprime`, `cost_dvd`, `lower_cost`, `necessary` and `sieve`.

Define a failure of the necessary conditions by
\[
 F(i) \quad\Longleftrightarrow\quad
 H_i<\delta_i\ \lor\ \neg\mathrm{Sieve}(i)\ \lor\ \neg\mathrm{Candidate}(i).
\]
The declarations `Gate.half_sieve` and `Gate.obstruction_sieve` respectively prove
\[
\begin{aligned}
 \forall i,\ F(i)
    &\ \Longrightarrow\ \neg\mathrm{Recycling.Bounded}(1/2),\\
 \forall^{\mathrm{eventually}} i,\ F(i)
    &\ \Longrightarrow\ \neg\big(\text{upstream square statement}\big).
\end{aligned}
\]
In particular, proving \(H_i<\delta_i\) eventually on this **unconditionally defined** sequence would suffice for a disproof. No bound on the frequency of small modular residues over this sequence has been proved. The square target appears only through `type_of%`.

**Finite tests.** The [program](experiments_r2/gate.py) and [output](experiments_r2/gate.txt) verify \(H<\delta\) for cuts 6 through 29 inclusive, where the cut index counts choices from \(1/2\). At cut 29, \(H=412923\) and \(\delta\) has 167,953 bits. The tests have false positives in general. With \(L=7\) and either \(a=2\) or \(a=3\), the same \(k=5,g=1,H=\delta=1\) passes both divisor tests. The updated numerators are 1 and 26 respectively over \(35^2\). Only the first gives a hit.

### How fast ordinary defects grow while choices continue

[`Inert.half_seed` and `half_three`](r2/Inert.lean) study the ordinary positive cuts directly. The eleventh root at \(1/2\) is \(K=244010721780\). If \(11+2n\le i\) and the remainder at upstream index \(i+1\) is nonzero, some \(j\in\{i,i+1\}\) satisfies
\[
                 K^{2^n}<128(D_jD_{j+1})^7.
\]
The proof propagates \(B^6\le k^{19}\) and \(0<x-S<4/k^3\) from the certified seed. Two further roots grow to at least \(k^2\). If the LCM grows, use the adjacent-defect bound from Round 1. If it stays fixed through both steps with last new root \(c\), subtracting the two completions gives \(c^2\mid B D_{i+1}D_{i+2}\). This is enough to force a large defect. The related `half_iff` uses windows of four cuts. The [independent replay](experiments_r2/inert.txt) finds 49,665 bits in \(D_{26}\).

This removes the need to guess that a surviving long trajectory will have large defects. It still requires the trajectory to survive. The strict recurrence above avoids assuming that survival in the definition of the sequence under study.

## 4. Four terms, and the obstruction to a fixed list

[`Four.squarefree_four_iff`](r2/Four.lean) extends the [three-term classification](proofs/Markov.lean). Fix a reduced rational \(0<x=p/q<1\) with squarefree \(q\) and first root \(m\ge2\), so
\[
                  1/m^2\le x<1/(m-1)^2.
\]
Exactly four subtractions finish the expansion if and only if the following finite test succeeds. There is **no cutoff on \(q\)**.

1. Choose positive integers \(h,V\) with \(hV<36m^4\).
2. Choose positive divisors \(a\mid h\) and \(U\mid m^6a^2+V^2\).
3. Compute
   \[
   b=\frac{m^3a^2+mU^2}{V},\quad c=\frac{m(a^2+b^2)}{U},\quad
   n=\frac{hb}{m},\quad r=\frac{nc}{b},\quad s=\frac{nc}{a}.
   \]
4. Check `Pattern`, including the sum, the increasing order and the exact greedy choices with deletions. Lean uses natural division with this final check. Every actual stop has a tuple with exact divisions.

To see why this is finite, write \(\ell=\operatorname{lcm}(n,r,s)\) and use weights \(a=\ell/s,b=\ell/r,c=\ell/n\). The general three-term tail lemma allows an earlier sum \(A/B^2\). Three integer versions of the Vieta exchange give
\[
 cU=B(a^2+b^2),\quad bV=B^3a^2+BU^2,\quad UW=B^6a^2+V^2.
\]
The upper greedy inequalities, with the allowances for deleted roots, bound \(hV\) where \(h=Bn/b\). At four terms \(B=m\). The argument gives the explicit bound
\[
 n<5\cdot36^5m^{32},\quad r<12m^2n^2,\quad s\le mnr,\quad
 q\mid mnr,\quad q<12(5\cdot36^5)^3m^{99}.
\]
See `squarefree_height` and the [derivation](experiments_r2/four.md). The tail result `squarefree_box` requires two upper inequalities for the last three roots. They have been established here in the four-term setting. An arbitrary long deleted prefix would require further work.

| First root | Parameter tuples tried | Distinct squarefree four-term inputs |
|---|---:|---:|
| 2 | 124,376 | 19 |
| 3 | 1,449,685 | 24 |

The counts come from [Python](experiments_r2/four.py) with [saved output](experiments_r2/four.txt). Lean proves the parametrization and separately certifies `large_example`, including squarefreeness and actual upstream stopping, for
\[
 x=\frac{73618981016204660996597}{294475924064818643951570},\qquad
 (m,n,r,s)=(2,5816382805,430343984993429,17322113180283449644210).
\]

A second result explains a limit of the method. The weaker requirement \(q^2\mid mnrs\) already allows arbitrarily large **first** roots in genuine four-term words. `Four.unbounded` constructs such a family by alternating \(v=(m^6+1)/u\) and \(m'=(v^2+1)/m\), starting at \((m,u)=(2,1)\). Squarefreeness is unproved for the full family. The inputs vary and each expansion stops.

## 5. Odd greedy and the primes of the whole remainder

[`Support.rank`](r2/Support.lean) uses the entire prefix. Write \(x=a/b\in(0,1)\) in lowest terms, \(R_n\) for the remainder after \(n\) odd choices, \(R_0=x\), and \(w=\omega(\operatorname{den}R_n)\) for the number of distinct prime divisors. For **every** positive \(R_n\) and integer \(t\ge0\) satisfying \(2^{n+48}a\le2^{2^t}\), Lean proves
\[
             n\le w+t+11,\qquad (n-w)!\le2^{n+48}a .
\]
Here \(n-w\) is truncated at zero. The bound applies even when the starting denominator is even. This last feature limits what the inequality alone can prove about odd denominators.

The key integer is
\[
 J=\frac{b\prod_{d\in F} d}{\operatorname{den}R_n},
\]
where \(F\) consists of all chosen odd labels. At each prime of the reduced remainder, the required exponent is supplied by the initial denominator or by one member of \(F\), since the remainder denominator divides the LCM. Select at most one such label per prime. The product of **all unselected labels** divides \(J\) by `cover` and `charge`.

An independent Archimedean estimate bounds \(J\). At time \(j\), all odd labels at least \(1/R_j+2j\) are still available. Hence the next label \(d\) is below \(1/R_j+2(j+1)\). As long as the remainder is positive this yields
\[
 \frac1{R_{j+1}}>\frac1{R_j}+\frac{1}{2(j+1)R_j^2}.
\]
A finite initial table and induction give \(1/R_j\ge4(j+1)2^{2^{j-11}}\) for \(j\ge11\). From \(j=12\) onward the usual bound \(d<1/R_j+2\) holds despite deletion. Thus \(R_{j+1}d\le2R_j\) there, and \(32R_j\) suffices for the first twelve steps. Multiplying gives \(R_n\prod F\le 2^{n+48}x\), so \(J\le 2^{n+48}a\). Every unselected label is at most this budget. At most \(t+11\) labels can be that small. Distinctness also bounds their product below by the factorial of their count.

The definition `Sparse x` asks for **one** \(n,t\) satisfying the size condition and \(w+t+11<n\). The statements `sparse_iff` and `reduction` prove that eventual zero is equivalent to such a witness, and that the main upstream question is exactly whether every admissible odd-denominator input has one. A positive orbit that lasts forever would have to keep acquiring distinct denominator primes at nearly one per step. No upper bound contradicting this growth for all odd-denominator inputs has been proved.

The [finite check](experiments_r2/support.txt) used all 3,410 reduced inputs with odd denominator at most 129. There were 17,709 positive cuts and the longest positive prefix had length 17 at \(84/85\). The [program](experiments_r2/support.py) fully factors small denominators and uses pairwise coprime divisors as lower witnesses for the count on larger ones. The even-denominator control \(1/4\) lies outside the main problem.

## 6. Comparator audit and the remaining mathematical question

The exact [truncated Vojta statement](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292) fixes the geometric data, degree bound and error before giving a proper exceptional set. The [sharp higher abc statement](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/SharpHigherABC.lean#L50-L63) fixes the arity, error and degree bound before giving its exceptional polynomial. The three-term case fixes that polynomial to 1. Neither signature supplies an exceptional locus uniform in increasing tuple length. The [existing analysis of fixed blocks](sq-repo/docs/THEORY_REPORT_R3.md) also leaves possible late stops. The [audit notes](experiments_r2/audit.md) spell out the dependence on the data.

For the strict sequence a concrete missing estimate would show that its residue is eventually greater than the gcd allowance, or that every remaining late index fails one of the divisor tests. Large prime powers charged at earlier positive cuts cannot establish this estimate. The prime-power theorem concerns a potential final defect and leaves mixed defects and 1 possible. No deduction of the missing estimate from the exact comparators was found, so there is no completed `ConditionalDisproof.lean`. All Round 2 theorems, including the implications with explicit arithmetic premises, were audited without any comparator assumption.

