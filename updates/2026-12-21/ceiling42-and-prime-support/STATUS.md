# Erdős 282 · odd greedy denominators

The conjecture remains open. The ceiling in this reduction is **42**, and the unrestricted search for large primitive symbols starts at **43**. The first new locally surviving cycle after 35 appears at **37**. A second one appears at **40**.

## Verification result

[`./verify.sh > verify.log 2>&1`](verify.log) exited with status **0**. All 17 local proof modules compiled with warnings treated as errors. The final run reused the 37 checked local and reference objects and ran a fresh Lean audit. It checked all **1,395** local theorem and lemma declarations. There were zero warnings, zero errors and no occurrences of `sorry`, `admit`, `native_decide` or custom axiom declarations in the local proofs. The union of axiom dependencies was exactly `[propext, Classical.choice, Quot.sound]`.

The independent generator check reproduced all eight certificate files byte for byte. The computational scan covered ceilings 36 through 45 and replayed 512 steps for each of the 11 locally surviving cycles. See the [separate scan log](experiments/survivors.log) for the prime-by-prime data.

## Ceiling classification

The ceiling concerns the reduced numerator `Forced.U x i` of the original rational recursion, including deletion of earlier choices. For a passing word the corresponding function is `primitiveSymbol a i = a i / gcd (a i) (a (i+1))`. The five candidates, up to cyclic shift, are `OddGreedy.Box42.cycle r`. Every cancellation on these tails is one.

| Index | Letters | Maximum |
|---:|---|---:|
| 0 | 8, 11, 16, 13, 16, 11, 8, 13 | 16 |
| 1 | 19, 20, 29, 20, 19, 34, 25, 34 | 34 |
| 2 | 16, 19, 32, 29, 26, 23, 34, 29 | 34 |
| 3 | 23, 24, 25, 36, 23, 30, 37, 30 | 37 |
| 4 | 24, 35, 36, 37, 40, 27, 32, 37 | 40 |

[Classification.lean](proofs/Classification.lean) gives a single classification for every natural ceiling through 42. In `OddGreedy.PowerTest`, `TerminatesThrough B` means eventual termination for every input in the upstream domain whose reduced numerators are eventually at most B.

* `forced_bounded_cycle` gives an actual suffix of the rational recursion, the maximum bound on its cycle, and the denominator equations `Path`. The entry index can depend on the input.
* `classified_explicit` proves that termination through B is equivalent to excluding every real parameter passing on a listed word with maximum at most B. The reverse construction starts a genuine rational recursion using the reference theorem `Hits.chain`. The other direction shifts to a sufficiently large full turn using `Path.enter`.
* `classified_transcendental` restricts the parameters to transcendental reals using [Global.lean](ref-core-odd/proofs/Global.lean). The specializations are `thirty_six_transcendental`, `four_transcendental` for 37–39, `five_transcendental` for 40–42 and `forty_two_transcendental`.

[RoundThree.lean](proofs/RoundThree.lean) connects this to the full conjecture. `test_scaled_cycle` proves that a passing word with primitive symbols eventually bounded by 42 has a tail equal to a **fixed odd multiple** of one of the cycles. The corresponding shifted wave divided by that multiple passes on the cycle. The constant follows by comparing the reduced and unreduced denominator laws.

`unrestricted_round_three` proves the equivalence of `(type_of% @Erdos282.erdos_282)` with the conjunction of the following exclusions.

1. No transcendental real passes on any of the five cycles.
2. No transcendental real $t$ and integer $43\le k\le\lfloor t\rfloor$ give a passing decoded word `symbols t k` with coprime first two symbols, primitive letters at least 43 arbitrarily late, and every eventual period divisible by eight.

The proof lifts [unrestricted_round_two](ref-core-odd/proofs/Triple.lean) by restarting at a large primitive symbol, or applying `test_scaled_cycle` in the bounded case. `unrestricted_round_three_support` also imposes the two-prime condition below on every positive periodic tail in the second exclusion. Only the type of the upstream conjecture is used.

## Kernel computation

[Box42.lean](proofs/Box42.lean) extends the cancellation bound and initial table. The first graph has 1,081 labels, requiring 11 bits per lookup index. The window representation retains the original six bits each for the numerator and cancellation. For a step $(a,c,g)$ write the chosen denominator as $d=hk$, with $h$ the least positive integer such that $g\mid h^2$. For odd $k$ the two denominator residues are computed from

$$x=ahk-gc,\qquad y=a(h^2/g)k^2-chk.$$

This also works at primes dividing the cancellation. The two-step square test and the residue masks come from [Sieve.lean](ref-core-odd/proofs/Sieve.lean). [Graph.lean](ref-core-odd/proofs/Graph.lean) checks every possible transition. It must drop rank, fail the indicated test, or extend into a checked window of equal rank. On an infinite path rank stabilizes at each layer. No trust in the graph generator or its strongly connected components is required.

[Segments42.lean](proofs/Segments42.lean) records interval bounds as proposition indices so joining checked segments only needs arithmetic on the bounds. The eight generated files [Refine42_1](proofs/Refine42_1.lean) through [Refine42_8](proofs/Refine42_8.lean) check 21 successive layers by `decide +kernel`. Their window counts in order of increasing length are

```
 1081  3603  7940 13937 18630 22056 22561 20832 16605 12835 10721
 2781   728   423   273   104    80    80    72    72    64    40
```

The certificate introduces expensive tests only when useful, including a selected rotation at modulus 16,384 and a late exclusion at 2,401. `Box42.rotations` checks all 40 distinct length-22 windows, all rotations, and the successor counts. `Box42.Trace.exact_cycle` proves the eventual sequence of letters and cancellations.

[Certificate6.lean](proofs/Certificate6.lean) and [Pass6.lean](proofs/Pass6.lean) supply the original module interfaces used by [Ceiling.lean](ref-core-odd/proofs/Ceiling.lean) and [Triple.lean](ref-core-odd/proofs/Triple.lean). They derive the earlier 33 and 35 conclusions from the larger certificate using the exact maxima. The two old terminal data definitions in `Pass6` are retained for the reference rotation check. The reference sources are unchanged.

## Periodic words and prime support

[WheelTail.lean](proofs/WheelTail.lean) strengthens the normalization in [Period.lean](ref-core-odd/proofs/Period.lean). For a passing word each adjacent gcd divides the next. Hence on a positive periodic suffix it is constant from the very beginning of that suffix. Dividing by it gives the actual primitive symbols $u_i$. More generally the gcd eventually stabilizes if the original word visits any bounded set arbitrarily late.

[PhaseSupport.lean](proofs/PhaseSupport.lean) and [PrimeSupport.lean](proofs/PrimeSupport.lean) give restrictions for **every** passing word of positive eventual period, including 8 and $8m$ for $m>0$. In every eight consecutive positions of that suffix, each possible pair

$$\left(u_i\bmod 4,\;\left(\frac{2u_{i+1}}{u_i}\right)\right)\in\{1,3\}\times\{-1,1\}$$

occurs exactly once among the odd letters. The character is the Jacobi symbol. The adjacent square condition flips the residue class every two steps, and the reciprocity lemma `Wheel.flip` reverses the sign every four. This gives `test_period_signs`.

At the class-three negative phase, the character of $-1$ detects a prime $q\equiv3\pmod 4$ to odd exponent. At the class-one negative phase, for the next letter $B$, both $2B$ and $-2B$ have negative character. Their characters at $q$ cannot both be negative, so one detects a **different** odd prime $r$ to odd exponent. The factorization proofs remove every even multiplicity.

* `test_period_support` and `test_period_eight_support` give these two distinct primes already in the odd letters. `no_test_single_odd` excludes support in $\{2,q\}$ on even one eight-step interval. `no_test_dyadic` and `no_test_two_powers` give the explicit power forms $2^h$ and $2^h q^k$. `no_test_single_odd_raw` covers the original letters.
* `test_recurrent_support` gives this obstruction eventually under the bounded-return condition alone.
* `test_period_neighbour` gives a further alternative at each negative phase. For the odd letter $A$ and next even letter $B$, either $4\mid B$, $v_2(B)$ is even and $A\equiv3,5\pmod8$, or some odd prime $p$ occurs to odd exponent in $B$ with $(p/A)=-1$. This follows by factoring the numerator $2B$ of the character.

The two-prime bound is attained among the local candidates. Cycle 0 has just 11 and 13 as odd prime divisors. Its four odd positions, in order, have pairs $(3,-1),(1,-1),(3,1),(1,1)$ up to cyclic shift. This observation concerns the local tests. Whether any real parameter passes on that cycle is still open.

## Exact computational thresholds

[The scan and lift checks](experiments/survivors.log) use [the probe](experiments/probe_ceilings.py) and [survivors.py](experiments/survivors.py). The scan through 45 is a separate computation outside Lean. It checks the full labelled windows at length 28. Every smaller alphabet embeds in the alphabet at 45. Each listed rotation survives at its own maximum by the local checks below. Separate runs at 36 through 42 gave the same counts.

| Ceiling | Surviving indices | Rotations | Cycles |
|---|---|---:|---:|
| 36 | 0–2 | 24 | 3 |
| 37, 38, 39 | 0–3 | 32 | 4 |
| 40, 41, 42 | 0–4 | 40 | 5 |
| 43 | 0–7 | 58 | 8 |
| 44, 45 | 0–10 | 82 | 11 |

| Index | Additional letters | Cancellation factors |
|---:|---|---|
| 5 | 26, 43 | 1, 3 |
| 6 | 16, 19, 32, 21, 34, 43, 24, 29 | all one |
| 7 | 18, 29, 32, 43, 24, 29, 36, 43 | all one |
| 8 | 16, 17, 32, 31, 34, 41, 44, 31 | all one |
| 9 | 22, 37, 22, 43, 44, 37, 44, 43 | all one |
| 10 | 22, 37, 32, 43, 44, 37, 44, 43 | all one |

The first nontrivial cancellation occurs at 43. This is why 42 is the last ceiling for the reduction to periodic words with unit cancellation by this sieve. At index 5 the common scale triples every two steps. The period of the reduced labels does not give a period of the original word.

### Why the new cycles survive local tests

For every relevant prime, the lift checker records a ball $x\bmod p^k$ and follows $F(x)=x(x+gc)/(ag)$. Write $q=v_p(ag)$ and $s=v_p(2x+gc)$. A unit center with $k>q$ and $v_p(x+gc)=q$ has unit output. The difference identity gives precision $k+\min(k,s)-q$. When $s<k$, each further input digit changes the corresponding output digit by a unit multiple, so the image is the full predicted ball.

After a turn, either the image lies in the initial ball, or every step is onto its computed ball and the final ball covers the initial one. In the latter case the program solves backwards one digit at a time. For the cancellation pair at 43, multiples of 3 remain multiples of 3 at both steps. For all other required primes the same ball test applies.

The Chinese remainder theorem combines these choices for any prescribed finite number of turns. Taking a sufficiently large representative makes the odd greedy choices strictly increasing. The program independently replays 512 steps for every candidate by reducing precision after each exact division. In particular the new cycles at 37 and 40 use initial representatives of 2,534 and 2,655 bits. These finite prefixes can have different starting integers at different lengths. Existence of a single infinite passing orbit remains open.

## Reproduction

```bash
./verify.sh > verify.log 2>&1
python3 -B experiments/ceiling42.py --check
python3 -B experiments/survivors.py --scan
python3 -B experiments/probe_ceilings.py 36 37 38 39 40 41 42
```

The Python generators use NetworkX. The verifier checks the upstream file against commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, sets the reference paths, and runs every Lean invocation under the shared build lock with warnings treated as errors. The supplied `ref-core-odd` checkout has no saved objects. The needed sources are compiled locally against the existing `ref-synthesis-odd/.lean` objects. The local cache checks source, dependency and object hashes. Use `REBUILD=1 ./verify.sh` to force recompilation. The final audit imports the result, checks all local theorem and lemma types and checks each axiom set.
