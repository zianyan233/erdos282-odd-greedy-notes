# Four numerator primes in five consecutive terms

The main Lean declarations are [OddGreedy.Four.bound, terminate_of_few and terminate_of_four](proofs/FourWindow.lean). The first is an unconditional constraint on a surviving trace. The other two give termination of the upstream odd greedy algorithm under explicit tests. No bound on the numerator, cancellation or denominator is assumed.

## The finite inequality

Fix a start in the upstream problem and a shift \(s\ge6\). Write \(a_i/b_i\) for the reduced remainder at upstream index \(s+i\), after \(s+i+1\) choices. Let \(R_n=\sum_{i<n}(a_{i+1}-a_i-3)_+\) and put
\[
 W_n=\#\{i:i+4\le n,\ a_i\text{ odd},\quad
           \omega(a_i a_{i+1} a_{i+2} a_{i+3} a_{i+4})\ge5\}.
\]
Here \(\omega\) counts distinct prime divisors. In this note \(W_n\) counts numerator windows. Denominator support is written separately as \(\omega(b_n)\).

If the trajectory never reaches zero, then at **every** horizon
\[
 \boxed{\quad n\le 3a_0+30+58W_n+42R_n.\quad}                       \tag{1}
\]
A strict violation at one horizon proves eventual zero. With \(R_n=o(n)\), at least \(1/29\) of the windows starting at an odd numerator must contain five or more primes in lower density, since the parities alternate. In particular, rises at most three and at most four primes in every such window on a tail imply termination. The prime sets may change at every window.

The earlier [three-prime theorem](refs/main-odd/proofs/R3Window.lean) uses a different window and permits a different rise condition. Both tests remain useful. This one allows an odd-even-odd triple with four prime divisors and checks two more positions. A fixed set of four numerator primes is an immediate special case under the additive cap.

## Six steps before an odd peak

Let \(d_i\) be the next choice and \(g_i\) the cancellation. On the fresh tail the identities are
\[
 a_i d_i=b_i+g_i a_{i+1},\qquad b_i d_i=g_i b_{i+1},
 \qquad g_i a_{i+1}<2a_i.
\]
The cancellations, choices and denominators are odd. Adjacent numerators are coprime, have opposite parity, and are at least two. For two steps \(x\to E\to y\) with choices \(d,e\) and cancellations \(g,h\), elimination gives
\[
 x d^2+ghy=gE(d+e),\qquad 2gE\mid x d^2+ghy.                       \tag{2}
\]

[no_peak](proofs/FourPeak.lean) in the namespace `OddGreedy.Four` rules out the following pattern on seven consecutive numerators. The last one is odd, \(M\ge15\), and is at least as large as all three previous odd numerators. The six rises are at most three. Each of the **two** five-term windows beginning with an odd numerator uses at most four primes.

### Reflection for \(M>130\)

Every entry is between \(M-18\) and \(M+3\), which forces all six cancellations to be one by the strict gap bound. For odd neighbors of an even center, (2) implies \(x+y\equiv0\pmod4\), or modulo eight when \(4\mid E\). The last odd pair must be \(X,M\) with \(M-X=2\) or \(6\). It is coprime. In the case of a gap of six, both jumps are three, so a common factor three would violate adjacent coprimality.

The key implication in [reflect](proofs/FourCore.lean) uses a window
\[
                       x,E,y,F,z
\]
in which \(y,z\) are coprime, one equals \(M\), and both are at least \(M-6\). It asserts \(x=z\).

Suppose otherwise. The bounds and congruences show that \(x,y,z\) are pairwise coprime. Indeed \(y-x\) is one of \(-2,2,6\) and \(z-x\) is one of \(-4,4,8,12\). A difference of six in the first pair or twelve across the window forces the first two jumps to be three and hence \(3\nmid x\).

Those three odd supports and the prime two use all four places. The odd part \(u\) of \(E\) can use only the prime of \(z\), since \(E\) is coprime to both neighbors. As \(u\le E/2<z\), we have \(u\mid z\). It divides the nonzero difference \(E-z\), whose absolute value is at most nine. The same argument applies to the odd part of \(F\) using \(x\). Both even centers exceed 120, so each is a multiple of 16. Their difference has absolute value at most twelve, forcing equality. Equation (2) now gives \(x\equiv z\pmod8\). The equality of centers and the rise and maximum conditions give \(|x-z|\le6\), a contradiction.

Reflect twice, first on the last five terms and then on the first five. The four odd entries must read \(X,M,X,M\).

### Why the alternating pattern fails

For an odd input at \(i\) define the Jacobi symbol
\[
               S_i=\left(\frac{a_{i+1}/2}{a_i}\right).
\]
It is nonzero. The local transport in [FourSign](proofs/FourSign.lean), adapted from the earlier symbol argument, gives
\[
 S_{i+2}=\left(\frac{-1}{a_{i+2}}\right)S_i,\qquad
 S_{i+4}=-S_i
\]
when the relevant five cancellations are one. The second equality uses the opposite odd residue classes modulo four at distance two. In particular the centers on the two rises \(X\to M\) must differ.

For a gain of six both centers are forced to equal \(X+3\). For a gain of two the options are \(X-1,X+1,X+3\). Either off-center option forces its center \(E\equiv2\pmod{12}\). Indeed (2) makes \(-3\) a square modulo \(E\), coprimality excludes \(3\mid E\), and the odd square congruence modulo eight gives \(E\equiv2\pmod4\). The Jacobi criterion on \(E/2\) gives \(E/2\equiv1\pmod3\).

* If \(E=X-1\), then \(X\equiv3\pmod{12}\). The denominator at the repeated \(X\) is unchanged modulo three. To see this, reduce the two step equations modulo three on each of the odd pairs \(0\to2\) and \(2\to0\), using that the final denominator is a unit and the intervening denominators divide it. In either case the product of the two choices is one modulo three. At an input divisible by three the next center is therefore fixed modulo three. The options \(X-1,X+1\) are distinct modulo three.
* If \(E=X+3\), then \(X\equiv11\pmod{12}\). For both possible centers \(X+1,X+3\) the symbol \((E/X)\) is one, using \((3/X)=1\). Thus the two symbols \(S\) agree, contradicting the sign flip.

These local cases are [alt_short](proofs/FourAlt.lean).

### Small peaks

For the odd values from 15 through 129, [FourLow](proofs/FourLow.lean) searches six steps backwards. A predecessor \(x\) of \(y\) lies in \([\max(2,y-3),M+3]\). The tests use parity, the odd maximum, the gap and coprimality constraints, and (2) for every consecutive triple. Odd residues of \(d\) modulo \(2gy\) suffice. The two designated products are tested for divisibility by a list of 32 certified distinct primes. Missing a prime only enlarges the search. The alternating gain of two is removed by the preceding argument, since in that pattern even the small peaks force six unit cancellations.

`LowSearch.witness` embeds every admissible trace into the search. `LowSearch.checked` evaluates it in the Lean kernel and finds no survival. The Python exploration used to design the search is unnecessary for verification.

## Counting exceptions

The proof of (1) uses \(\Phi(x)=0\) for \(x<15\) and \(\Phi(x)=3(x-7)\) otherwise. At every odd vertex \(i\), [odd_bound](proofs/FourWindow.lean) gives
\[
 i+\Phi(a_i)\le 3a_0+29+58W_i+42R_i.                              \tag{3}
\]
Here are the backward steps of the induction. For odd vertices \(p<i\), the increase in the left side is at most
\[
                 10(i-p)+18+3(R_i-R_p).
\]
This follows by summing the rise bound with excess and using \(3x\le\Phi(x)+39\) at odd inputs.

* If \(a_i\ge15\) and the last six steps include excess, take \(p=i-6\). The excess is at least two by parity, so the increase is at most \(42(R_i-R_p)\).
* With no such excess, if either of the two windows is wide, take \(p=i-4\). At least one new window is counted and the increase is at most 58.
* If both windows pass, the peak obstruction gives a larger odd input no more than six steps back. Its extra credit of at least six pays for the distance.
* At a low odd input look back 24 steps. Any excess pays for the distance. Otherwise [escape_local](proofs/FourEscape.lean) finds an earlier odd input of at least 15 within this range, worth at least 24. Indeed a run of 24 terms with only low odd entries and rises at most three has all but possibly the first term at most 16. The earlier forced-word certificate imposes four successive triple rules there, forcing a rise by five.

For high inputs before step six and low inputs before step 24, the initial allowance suffices. Taking the last odd vertex at or before \(n\) loses at most one and gives (1).

The result forces numerator prime diversity. It does not turn large denominator support into a bound on the number of these windows. In particular it leaves open whether the rise cap alone bounds or terminates every trajectory.
