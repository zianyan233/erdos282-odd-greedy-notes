# Three-prime windows and three-prime tails

Let \(a_i/b_i\) be the successive reduced positive remainders on a fresh tail. A step \(A\xrightarrow{g}B\) has
\[
 Ad=b+gB,\qquad g b'=bd,\qquad gB<2A.
\]
Here \(b,d,g\) are odd, \(A,B\ge2\) are coprime and have opposite parity, and \((A,g)=1\). Two steps \(A\xrightarrow{g}B\xrightarrow{h}C\), with choices \(d,e\), give
\[
                     A d^2+gh C=gB(d+e).                        \tag{1}
\]
In particular if \(B\) is even then \(A+ghC\equiv0\bmod4\), also modulo 8 if \(4\mid B\). All comparisons below are on the reduced numerators. Write \(\omega\) for the number of distinct prime divisors and call a positive power of two dyadic.

## 1. A local termination theorem with no fixed prime set

**Theorem.** Suppose each sufficiently late edge satisfies at least one of
\[
                    a_{i+1}\le a_i+3,\qquad a_{i+1}^2<2a_i^2.   \tag{2}
\]
Assume that for every sufficiently late triple \(O,E,O'\) with \(E\) even and non-dyadic and \(O\le2O'\),
\[
                            \omega(OEO')\le3.                   \tag{3}
\]
Then the greedy remainder is eventually zero. Neither a common set of primes nor a bound on the cancellation factors is required. In particular, with the rise cap three, every infinite orbit would have infinitely many windows of three terms using at least four primes.

The [pair lemmas](proofs/R3Pair.lean) and [termination proof](proofs/R3Window.lean) verify this on the original recursion, including the initial deletion of used denominators. The main theorem is `OddGreedy.R3.terminate_of_windows`. The version with three primes on every window and an additive rise cap is `terminate_of_three_primes_per_window`. The inequality with \(\sqrt2\) may be taken non-strict for positive integer numerators by irrationality.

**Proof.** Assume nontermination. Whenever (3) applies, the two odd neighbors are powers of one prime. Indeed at least two primes divide \(E\), and by coprimality both are unavailable to the neighbors. If also \(O'\le2O\), this forces \(O=O'\), since distinct positive powers of an odd prime differ by a factor at least three.

For input \(a\ge8\), (2) implies the strict quadratic bound. If \(O,O'>11\) then \(E>8\) as well. Thus \(O'<2O\). When \(O\le2O'\), the center must be dyadic. Otherwise \(O=O'\) as above, and the two ratio bounds force both cancellations to be one. For if either were at least three, that step would have ratio below \(2/3\) and the other step would have ratio above \(3/2\). Now (1) would give \(2O\equiv0\bmod4\).

Take the smallest odd numerator \(m\) on this tail. Suppose \(m>11\) and consider seven consecutive terms
\[
                           m,P,A,Q,B,R,C.
\]
The first center \(P\) is dyadic and \(A<2m\). Then \(A<2B\) makes \(Q\) dyadic. We have \(Q<2P\), and \(P<\sqrt2 m\le\sqrt2 B<2Q\), so \(Q=P\). Thus \(B<2m\) as well, and the same argument gives \(R=P\). Every step from \(P\) back to \(P\) through \(A\) or \(B\) has cancellation one. At each odd center (1) forces a square root of \(-1\) modulo that center. All its prime factors are therefore 1 modulo 4. Hence \(A\equiv B\equiv1\bmod4\), contradicting \(A+B\equiv0\bmod4\) at \(Q\).

Finally an odd numerator \(O\le11\) cannot be followed two steps later by \(O'>11\). Indeed \(E\le15\), and if \(E\le8\) then \(O'\le11\). Otherwise \(E\) is non-dyadic, and \(O'\le2O\). To see the latter use (2) twice if \(O\ge8\). For \(O\le7\), \(E\ge9\) forces \(O=7\) with \(E\le10\) by parity and (2), giving \(O'\le14\). Condition (3) now forces equality. Consequently all subsequent numerators are at most 15. The [pinned kernel certificate](repo-latest/lean/forced_word.lean) forces a visit to 16 in any infinite tail bounded by 16, a contradiction.

The threshold in (2) has a matching obstruction for local methods. The [lifting construction](R3_WILDCARD.md#the-square-root-of-two-threshold-on-three-primes-is-sharp-for-local-arguments) gives arbitrarily long ordinary prefixes for every larger multiplicative cap on just three fixed primes, with the same prescribed word at every length for that cap. This is a statement about varying starts.


## 2. A positive-density alternative on every orbit

Take any infinite fresh tail and divide it into consecutive two-step transitions \(O_j,E_j,O_{j+1}\) starting at an odd numerator. Call a transition exceptional if at least one of its two edges violates (2), or if \(E_j\) is non-dyadic, \(O_j\le2O_{j+1}\) and \(\omega(O_j E_j O_{j+1})\ge4\).

**Theorem.** The exceptional transitions have positive lower density, with an absolute positive lower bound. In particular it suffices for termination that violations of (2) and (3) each have density zero.

**Finite low segments.** There cannot be 29 consecutive terms in \([2,15]\). In fact [the certificate](repo-latest/lean/forced_word.lean) checks every 19-edge continuation in the range through 16, starting with all residues available. Its rule at offsets \(13,14,15\) from \(t\) uses only the 19 edges starting at \(t+1\), by inspection of the recursion. With terms 0 through 28 available one can apply the rule at \(t=0,\ldots,7\). The eight nonzero input pairs of the rule form a single cycle under the pair shift, and it visits 16. This use of a finite segment follows from the recursion, while the Lean theorem in §1 uses its infinite version.

**Proof of the density statement.** Put \(H(O)=\lfloor\log_4(2O^2)\rfloor\). Every transition increases \(H\) by at most two since \(O'<4O\). On a consecutive run of nonexceptional transitions, once \(O\le11\) it stays there and the intervening even terms are at most 15 by §1. There can be at most 14 such transitions by the certificate.

While both odd terms exceed 11, \(H\) is nonincreasing. Indeed, a non-dyadic center requires \(O>2O'\) by §1, so the rank drops by at least one. At a dyadic center \(2^k\), the strict quadratic bounds yield
\(H(O')\le k\le H(O)\).
Three successive transitions cannot preserve the rank, as that would give three identical dyadic centers. The intervening two odd terms would be 1 modulo 4 and their sum 0 modulo 4, as in §1. A transition into the small range also cannot increase the rank.

Consequently on any run of \(t\) nonexceptional transitions the rank change is at most \(6-t/3\), allowing one transition into the small range, up to 14 there and a rounding error. If \(M\) of the first \(n\) transitions are exceptional, summing over at most \(M+1\) runs gives
\[
                  n\le25M+18+3H(O_0).
\]
This paper proof requires no global rise, support, or cancellation hypothesis.


## 3. Coprime odd neighbors at the additive cap

For an odd-to-odd transition \(a\to c\to e\), mark it if \(c\) is non-dyadic, the three integers are pairwise coprime, \(g=h=1\), and \(|a-e|\) is 2 or 6. Such a triple contains 2 and at least three distinct odd primes.

**Theorem.** If \(\sum_{i<N}(a_{i+1}-a_i-3)_+=o(N)\), marked transitions have positive lower density. In particular this holds with eventual rises of at most three. No power-law hypothesis on \(g_i\) occurs here.

Here is the proof. Work first on an interval with every rise at most three.

* Any \(a\to c\to e\) with \(e>a\) has \(e-a\le6\). Both jumps are at least \(-1\), so either all rises have cancellation one, or the only possible non-rise is a unit drop. A drop \(A\to A-1\) with output at least 2 has cancellation one as \(3(A-1)\ge2A\). By (1) the difference is 2 or 6. For difference 6 both jumps are three, so a common factor 3 would divide the middle as well. Thus the flanks are coprime in either case, and the transition is marked unless \(c\) is dyadic.
* When \(a,e\ge13\) and \(|a-e|\le6\), both cancellations are one even for a descending transition. Indeed \(gh<4a/e\le76/13\). The value 5 is impossible on the first edge since \(c\ge e-3\) and \(5(e-3)\ge2(e+6)\). On the second edge use \(c\le e+9\) and \(5e\ge2(e+9)\). If \(gh=3\), (1) forces \(a-e\equiv0\bmod4\). Equality of the endpoints is impossible since \(a-3\le c\le a+3\) and \(a\ge13\). This leaves \(a=e+4\). For \(g=3\), \(e-3\le c<2(e+4)/3\) leaves \((e,c)=(13,10),(15,12)\). For \(h=3\), \(3e/2<c\le e+7\) leaves \((13,20)\). The middle 12 is not coprime to 15. At either other center, \(-3\cdot17\cdot13\equiv2\bmod5\) must be a square by (1), impossible. This proves the claim. Hence \(|a-e|\) is 2 or 6, and failure of coprimality between flanks requires both to be divisible by 3.

Consider any unmarked run and any odd term \(m>11\) in it with at least three more transitions available. If none of the next three odd terms is below \(m\), the first transition must rise by the second observation, and its center \(P\) must be dyadic. The odd term after \(P\) is at most \(P+3\le m+6\). The next odd term is at least \(m\) and can only increase through a dyadic center. If it decreases through a non-dyadic center, both endpoints would be multiples of 3 differing by 6, forcing the larger one to be \(m+6=P+3\), impossible. Therefore the second center is dyadic too. Every such center lies in \([m-3,m+9]\). This interval has only one possible power of two for odd \(m\ge13\), since its lower endpoint is at least 10 and its length is 12. The second center thus equals \(P\). Repeating gives a third center \(P\). On either \(P\to A\to P\), \(|A-P|\le3\) and \(P\ge16\), so both cancellations are one. As in §1, three such centers are impossible.


Thus starting at an odd value \(m>11\), within at most three unmarked transitions the odd numerator falls by at least two. Starting at \(m\le11\) it cannot leave that range, since the first upward exit would use a dyadic center at most 14, hence at most 8, which is impossible. The low part lasts at most 14 transitions by §2.

If an unmarked interval with the rise cap has \(t\) transitions, its net change in the odd numerator is at most \(24-2t/3\). To see this, successively take the blocks of at most three transitions giving a drop by two, leaving either a final part of length at most two with gain at most 12, or a low part of length at most 14 with gain at most eight. These bounds also apply to an interval starting in the low range.

In a general prefix of \(n\) transitions, remove the marked transitions and those containing any edge exceeding the cap. With \(J\) removed transitions and \(D\) the sum of the positive excesses, their total gain is at most \(6J+D\). Summing over the remaining at most \(J+1\) intervals gives
\[
                   2n\le92J+72+3O_0+3D .
\]
At most \(D\) of the removed transitions are due to cap violations. Thus when \(D=o(n)\) the lower density of marks among the transitions is at least \(1/46\). This is a paper statement. Cancellation one on these two edges is weaker than purity with respect to a whole future prefix.

