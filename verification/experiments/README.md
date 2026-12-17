# Reproducible arithmetic experiments and certificates

Run these from the workspace root with Python 3.10 or later and assertions enabled. They use only the standard library. The orbit probe reads the linked `prior-odd.lean`.

```bash
python3 experiments/root_growth.py
python3 experiments/theory_graph.py 16 31
python3 experiments/symbol_graph.py 16 25 30 31
python3 experiments/cylinders.py
python3 experiments/orbits.py
python3 experiments/departures.py
python3 experiments/diagonal.py 18
```

The [critical-point proof](../THEORY_AGENT.md) uses `theory_graph.py` to control the valuation of derivatives along transient paths. The separate `root_growth.py` checks the CRT barriers, integer weight identities and valuation formulas on finite test cases. The proofs for arbitrary lengths are in [the report](../THEORY_REPORT.md). Its Section 8 defines the triangular weight used in `diagonal.py`. That script enumerates the 13-adic tree with normalized derivatives and prints the exact numerator and denominator of the weight, along with its truncated value in thousandths. These measurements through depth 18 do not prove an asymptotic bound.

## 1. All bounded paths up to 31 have the same interior

Indices refer to the state **before** a subtraction. Assume the least eligible odd denominator is available. For a nonterminal step, let \(a/b\to c/e\) be reduced, \(d\) the chosen odd integer, \(r=ad-b=gc\), and \(g=\gcd(r,bd)\). Then

\[
 b+r=ad,\qquad ag e=b(b+r),\qquad 0<gc<2a.
\]

Every step with \(2\le a,c\le B\) appears among `options` in `symbol_graph.py`. The conditions used there follow from oddness of \(b,d,e,g\), \(\gcd(a,gc)=1\), and opposite parities of \(a,c\).

A vertex carries a numerator and sets of possible denominator residues. For \(m=p^k\), the code takes \(h=p^{v_p(ag)}\), \(D=p^{v_p(2a)}\), checking that both divide \(m\). For each source class \(x\bmod m\) it tests \(x+r\equiv a\pmod D\), source coprimality at \(p\), then all lifts \(z\bmod mh\) to compute

\[
 y=\frac{z(z+r)}h (ag/h)^{-1}\pmod m
\]

when integral, retaining only \(y\) coprime to \(2c\) at \(p\). This contains every actual image. Forgetting higher digits can admit extra paths.

Each pass initializes the chosen factors at *every* retained vertex and propagates all reachable tuples. A round of sink deletion can remove only the last edge of an actual path after previous cuts. A round of source deletion has the corresponding property at the start. Additional passes start from the surviving graph and may independently restore all higher digits. Hence the numbers of rounds add. The final test inspects every edge and every consecutive pair of edges. Each edge \((a,c,g)\) of the target word has a unique phase, and all pairs must advance that phase by one.

Write \(A=(8,11,16,13,16,11,8,13)\), with phase indices read modulo eight. For a path of \(n\) edges, every edge in \([L,n-R)\) follows \(A\) up to rotation, with \(g=1\). The cuts need not be optimal. The first pass uses 32, 27, 25 and all primes from 7 through \(B\). The additional passes use the moduli shown.

| Bound | Pass | Vertices, edges before trimming | Vertices, edges after | Initial cut | Final cut |
|---|---|---:|---:|---:|---:|
| 16 | first | 1703, 2058 | 64, 64 | 17 | 16 |
| 25 | first | 33859, 38771 | 368, 368 | 59 | 34 |
| 30 | first | 184571, 214568 | 4110, 4316 | 70 | 36 |
| 30 | 49,169,243,625 | 32612, 33752 | 4968, 4968 | 33 | 18 |
| 31 | first | 448326, 519877 | 18414, 20232 | 70 | 36 |
| 31 | 49,169,243,625 | 177885, 194992 | 38410, 42801 | 57 | 18 |
| 31 | 1024,289,961 | 275031, 293772 | 9872, 9872 | 25 | 24 |

In particular \(L=152,R=78\) suffice through 31. An infinite path with numerators in this interval must follow the word from edge 152 onward, by taking arbitrarily long restrictions. This is a finite computational implication valid without any denominator cutoff. Existence of a single ordinary integer realizing the infinite word remains open.

## 2. Exact cylinders and ordinary minima

Start at \(a_0=8\), with odd \(b_0>8\). Let \(E_N\) require \(8N\) transitions following \(A\) and \(g=1\), ending at \(a_{8N}=8\). No condition on the next step is included. Write

\[
 P=2^{10}11^2 13^2=20939776.
\]

For every \(N\ge1\), \(E_N\) is exactly \(512^N/4\) classes modulo \(4P^N\) among the indicated starting denominators. None contains an integer from 9 to 16, since the required dyadic class forces 13 there and the 13-adic condition excludes it. Thus the usual least-odd choice agrees with the distinct-denominator convention throughout. Indeed \(b/a>2\) initially and the next inverse remainder exceeds the last chosen denominator when \(0<r/a<2\).

On the target word, a step sends \(x\) to \(x(x+c)/a\). The two-input difference equals \((x-y)(x+y+c)/a\). Over each relevant branch the secant has fixed valuation. The resulting map scales distances by a fixed factor and is onto its target ball, since after normalization it gives injections and hence bijections at every finite precision. This also transports uniform measure on a branch to uniform measure on the target. Integrality of the chosen odd units and reducedness on this word are exactly the local tests at 2, 11, 13. Other primes cannot obstruct a step with \(g=1\).

* At 2 the first step requires \(b_0=13\bmod16\), mapping onto all odd \(b_1\). Starting at odd phases \(1,3,5,7\), each pair of steps requires respectively \(b_i\in\{7,9\}\bmod16\), \(\{7,9\}\bmod16\), \(\{1,7\}\bmod8\), \(\{1,7\}\bmod8\). In each branch the odd-phase secant has valuation 1 and the next even-phase secant valuation 0. Each pair maps onto all odd outputs with expansion \(2^{v_2(A_{i+1})-1}\). There are \(4N-1\) complete pairs after the first step. The final odd phase requires only an odd input. This gives \(16^N/2\) classes modulo \(2^{10N+2}\).
* At 11, the initial two steps require \(b_0\in\{2,9\}\bmod11\). Each block starting at phase 2 through the next 11-division has two branches \(\{4,5\}\). Each block starting at phase 6 has four regular branches \(\{1,3,6,8\}\). The critical class 10 maps to \(b_2'=7\bmod11\) on all lifts mod 121, ruling it out whenever another phase-2 block must follow. These blocks are used \(N\) and \(N-1\) times, respectively. The terminal two steps impose no further 11-condition. All regular blocks map onto \(\mathbb Z_{11}\) with expansion 11. This gives \(8^N/2\) classes modulo \(11^{2N}\).
* At 13 there are \(N\) pairs of four-step blocks, the first starting at phase 0 with choices \(\{4,11\}\bmod13\), the second at phase 4 with \(\{6,9\}\bmod13\). Each branch maps onto \(\mathbb Z_{13}\) with expansion 13. This gives \(4^N\) classes modulo \(13^{2N}\).

The local dimensions for the infinite intersection in these three coordinates are \(4/10,\log 8/\log121,\log4/\log169\), respectively. At each full round after the boundary blocks all children are equal-radius disjoint balls, with the branch counts and radius ratios just computed. Equal mass on each child gives the matching lower dimension by bounding the measure of a ball between consecutive scales.

`cylinders.py` computes these residue sets for \(N=1,2,3,4\) by lifting against the whole preceding word. It cross-checks \(N=1\) by exhaustive higher-precision evaluation. To minimize the ordinary denominator, write each CRT residue as a sum of three local contributions modulo \(M=4P^N\). Sort the sums for 11 and 13. For a 2-contribution \(x\), binary search the first sum at least \(9-x\bmod M\), wrapping if necessary. This gives the least integer above 8 for that \(x\), and then the least over all \(x\). For example the fourth minimum is found without enumerating 17,179,869,184 CRT classes.

## 3. Actual trajectories, cancellations, and prime factors

The probe `orbits.py` uses the following exact identity, a consequence of \(a d=b+r\) and \(\gcd(a,r)=1\).

\[
 g=\gcd(r,bd)=\gcd(r,b^2).
\]

For \(p\mid b\), write \(t=v_p(b)>0\) and \(w=v_p(r)\). If \(w<t\), then \(v_p(e)=t\). If \(w=t\), then \(v_p(e)=v_p(d)\ge t\). If \(w>t\), then \(v_p(d)=t\) and \(v_p(e)=\max(0,2t-w)<t\). In particular, while \(g=1\), every \(d\) introduces prime factors disjoint from all earlier ones, since a common prime of \(b,d\) would divide \(r\) and \(g\).

To avoid storing doubly exponentially growing integers, start with enough precision for every step. While \(2\le a\le16\), the local modulus loses at most the factor \(ag\mid\operatorname{lcm}(1,\ldots,32)\) per step. Recover \(r=(a-b)\bmod 2a\), compute the exact \(g\), and divide the modulus by \(ag\) after applying the map. The extra prime powers track valuations at odd primes through 47 with cap 10. The first nine transitions are independently checked with ordinary integers when reached. The prime factorizations of \(b_0,d_0,d_1,d_2\) on the first minimal input are complete. The later logs concern only the specified small primes.

| \(N\) | Minimum \(b_0\) over \(E_N\) | Next numerator | Next \(g\) |
|---:|---:|---:|---:|
| 1 | 121229 | 1 | 3 |
| 2 | 24292165005 | 1 | 11 |
| 3 | 509540867355661 | 1 | 3 |
| 4 | 11928032086596799197 | 1 | 3 |

The old Lean rows select a narrower itinerary. Each row writes the required parameter as \(j+ms\) and sends it to \(F(s)=k+ls+ds^2\), with \(l\) a unit and \(d\) divisible by every prime of \(P\). The secant is a unit, so back-substitution yields one parameter modulo the product of all consumed \(m\)'s, namely \(P^N\). The script inverts with Newton iteration and checks the row identities directly. The least denominator on this itinerary is \(277+1144t\) for the least nonnegative solution \(t\). At \(N=1\) this gives 10828032349, followed after the target block by numerators \(11,16,13,16,1\). At \(N=8\) the continuation is \(11,16,29\), leaving the range with no cancellation. The script records further cases. No general statement about the least representatives follows from this sample.

## 4. Exact first-exit law at any complete cycle

Here probability means natural density in the ordinary initial denominators, conditioned on \(E_N\) for fixed \(N\ge1\). Each finite condition is a CRT cylinder. The argument below applies uniformly in \(N\).

For this subsection write phases 0 through 7 for the **next** attempted cycle. The three independent local starting variables are the preceding phase-7 denominator at 2 (uniform odd), the preceding phase-6 denominator at 11 (uniform), and the current phase-0 denominator at 13 (uniform). This follows from the onto branches in §2. At other primes \(p\), the original denominator remains unrestricted, and the current denominator is its image under the \(N\)-fold iteration of the full return polynomial modulo \(p\).

At \(p=3,5,7\), every residue maps to zero in one cycle. These primes divide the current denominator and remain present while the word continues. At 19 the one-cycle images 0, 3, 17 have multiplicities 8, 7, 4. Both nonzero values map to 17, which is fixed. At 29 the images 0, 7, 25 have multiplicities 2, 19, 8. Both nonzero values map to the fixed point 7. A nonzero image cannot hit zero at an intermediate phase of the next full return, because zero is absorbing. Thus the nonzero masses at 19 and 29 are always \(11/19\) and \(27/29\) when those primes are tested.

Here are all possibilities on the first departure, propagating the target only when the preceding steps matched.

| Phase | \(a\) | Possible defects on reaching that phase | Nonterminal choices other than continuing |
|---:|---:|---|---|
| 0 | 8 | 3, 11 | none |
| 1 | 11 | 4, 16 | 4 |
| 2 | 16 | 5, 13, 21, 29 | 29 |
| 3 | 13 | 4, 12, 16, 22 | 4, 2, 22 |
| 4 | 16 | 3, 11, 19, 27 | 3, 19 |
| 5 | 11 | 2, 8, 10, 18 | 2 |
| 6 | 8 | 5, 13 | none |
| 7 | 13 | 2, 6, 8, 20 | 2, 4 |

The finite verification in `departures.py` uses all odd starting classes modulo \(2^{15}\), all 121 starting classes at 11 and all 169 at 13. Those moduli suffice through the last required digit by direct precision accounting. A zero in its odd-prime tables records a preceding cancellation. In particular the potentially troublesome phase-7 defect 24 does not occur. For defects containing 3, 5 or 7 use \(g=\gcd(r,b^2)\). For instance 27 leaves either 3 or 1, and 18 leaves 2. On any departure to a numerator at most 4 the factors 5 and 7 remain in the denominator, by the valuation law since each occurs at most once in the defect. Such a path ends at numerator 1 within five more steps. Indeed at 4 only defect 3 with \(3\nmid b\) can survive. Its output denominator is \(b(b+3)/4\equiv1\bmod3\), forcing the step \(3\to2\). Every such step has output denominator \(b(b+2)/3\equiv1\bmod4\), forcing \(2\to1\). The only other option at 3 goes to 4, and at 2 the only other option goes to 3. Numerator 1 gives zero one subtraction later.

The conditional probabilities of upward exit in this next attempt are exactly

\[
 q_{29}=\frac5{22}\frac14\frac{27}{29}=\frac{135}{2552},\qquad
 q_{22}=\frac18\frac3{13}\frac{47}{121}=\frac{141}{12584},\qquad
 q_{19}=\frac1{32}\frac2{13}\frac5{11}\frac{11}{19}=\frac5{3952}.
\]

For the middle formula the preceding phase-6 residue at 11 must be one of four regular choices or the critical choice 10. Each regular choice gives a uniform current phase-2 residue. Of these, 9 out of 11 give a phase-3 denominator prime to 11. The critical choice gives phase-2 residue 7, also passing that test. Hence the factor \((4\cdot9+11)/121\). The chance to complete another round is \(\rho=512/P=1/40898\) by §2. The remaining probability is forced termination. In particular the first step alone yields numerator 1 with probability \(15/22\).

Since completing another round exactly replaces \(E_N\) by \(E_{N+1}\), these ratios apply again without any independence assumption between rounds. The chance to exit upward ever, before termination, is

\[
 \frac{q_{19}+q_{22}+q_{29}}{1-\rho}
 =\frac{11784721}{180273976}\approx0.06537117149.
\]

For a finite horizon of \(k\) more complete attempts, multiply this result by \(1-\rho^k\). The as-yet unresolved mass is bounded by \(\rho^k\), proving existence of the limiting natural density. This leaves open exceptional ordinary inputs surviving all rounds. The first-exit result also says nothing about termination *after* an upward exit.
