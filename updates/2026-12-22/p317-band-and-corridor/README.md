# Odd greedy #282: p317 band duration, corridor trapping, and native recrossings

**Status: OPEN_PARTIAL.** This update gives three results confined to the actual p317 level of the odd-greedy variant of [Erdős Problem #282](https://www.erdosproblems.com/282): a conditional duration lower bound for an owner band, a sufficient deep-residence trap, and exact finite controls showing which extra hypotheses are still needed. The source owner head is [23fc21d3](https://github.com/zianyan233/erdos282-odd-greedy-notes/commit/23fc21d3e055623e4058d52aa5f2baa498633b45), and the math baseline is [6d031147](https://github.com/zianyan233/erdos282-odd-greedy-notes/commit/6d03114793951f850c3bffe91e94411864a42b98). The owner’s `Band`/ `band_until` definitions are in BurnBand.lean (blob `588cf47e741b0dc25bbecf1d4e76d65ba1c7050e`). See the [companion carried-fee update](../carried-fee-connectors/) for exact recurrence, the unit work spectrum, and the raw Test convention.

These are paper proofs with executable exact integer certificates, **not new Lean theorems**. No infinite integer, p317 band at the lower bound, full p317 exclusion, or solution of HighExclusion is claimed.

## 1. A genuine p317 gain band must have at least 3,223 edges

The actual p317 height interval is $[75364,83743]$ and required gain is at least $8375=\lceil317^2/12\rceil$. Assume the cap of $+3$, the owner denominator and choice guards, and these actual endpoints/gain on one physical trajectory. Throughout the interval fees must be one: an odd fee at least 3 implies a destination smaller than $2\cdot83743/3<75364$. The denominator therefore keeps every prime it has acquired while the trajectory stays in the interval. In particular old 3 and 317 forbid their multiples as primitive heads.

The start is at most 75368 and the end at least 83739. For each $M=317j$ with $238\le j\le263$ and $3\nmid j$, the first upward crossing is compulsory. If $M\equiv1\pmod3$ it is $M-2\to M+1$ in class 2; if $M\equiv2\pmod3$ it is $M-1\to M+2$ in class 1. This follows directly from the cap, odd changes, and the forbidden physical heads. Their levels force these 18 crossings to occur in height order. They alternate class 1 and class 2, defining nine forward and eight reverse brackets. The crossing edges are genuine unit $+3$ bookends. For a forward bracket, $j=238,241,\ldots,262$, its bookended endpoints are $A=317j-1$ and $B=317(j+1)+1$, so $B-A=319$. Work is $W=\sum(3-\Delta h)$; the bookends cost zero. The unit Jacobi spectrum gives $W\equiv20\pmod{24}$ forward and $W\equiv4\pmod{24}$ reverse.

### Finite forward exclusions, with physical source order

The exact necessary projections and terminal vetoes give:

| Forward work | Head words after geometry and triple tests | After rough primes 5,7,11,13 | Extra-field survivors before the last intrinsic tests |
|---:|---:|---:|---:|
| 20 | 270 | 35 | 0 |
| 44 | 26,275 | 211 | 0 |
| 68 | 1,699,991 | 1,712 | 3 |
| 92 | 89,932,288 | 11,941 | 10 |
| 116 | 4,234,453,476 | 81,874 | 9 |

Every remaining word in the last column is rejected by a concrete actual denominator port. At work 68 those final veto primes are 47, 53 and 127; at work 92 they lie in $\{41,43,47,59,61,67\}$; at work 116 they lie in $\{41,43,53,59,71\}$. The replays certify the actual coordinated paths and not a sampling or statistical law.

To see why the certificates imply exclusion, for fixed $W$ write $T=(319+W)/3$ and $h_i=A+3i-w_i$. Cumulative work is nondecreasing and even, with $w_0=w_1=0$ and $w_{T-1}=w_T=W$. Construct a layered directed acyclic graph (DAG) from these adjacent heads and their work, keeping the literal endpoint, level, parity, old-prime and coprimality guards. An actual unit-fee triple $x\to y\to z$ has $(xq)^2\equiv-xz\pmod{2y}$. This imposes the unit square condition at all odd factors of $y$ and, for even $y$, modulo 4 and also modulo 8 if $4\mid y$. A physically valid word cannot be removed by these necessary tests.

At a prime $r$, propagate the *whole possible residue set of the same denominator* along each chronological word. At a unit source the transfer is $b\mapsto b(b+c)/h$ in $\mathbf F_r$ for the actual target $c$. At a divided source require $b=-c$, then allow every next residue consistent with reduction and the specified mask. That is a relaxation of the unknown higher digit, so an empty mask is an obstruction but a nonempty mask is **not** an integer lift. Keep previous constraints when appending a new coordinate. Graph merges with the same head state and the same residue sets preserve head-word multiplicities; no huge full-word expansion or independent per-row seeds are needed. In the work-20 proof only, a prime dividing a later compulsory head of the *same* band must be absent earlier, by fee-one persistence. The work-44 through work-116 vetoes do not need future absence; beyond the rough coordinates zero is allowed except at actual divided heads. In the final intrinsic tests one may even start with the whole field after the preceding divided port and still forbid the bad port further along the actual word. For example, work 116 leaves two different histories sharing the same physical 53-port suffix already fatal at work 68; the allowed raw image at the final port is $\{14,51\}$, missing the required 50. More earlier work did not alter that suffix.

It follows that each of the nine forward brackets has work at least 140, and each of the eight reverse ones at least 4. Therefore
$$
W_{\rm band}\ge9\cdot140+8\cdot4=1292,\qquad
T_{\rm band}\ge\left\lceil\frac{8375+1292}{3}\right\rceil=3223.
$$
The only endpoint pair compatible with equality, gain, parity and the exterior class-change costs is $75364\to83741$; it is not asserted realizable. The entire selected-band work congruence of the companion note also gives necessary edge-count classes for the four selected endpoint pairs:

| Selected endpoints | Necessary $T\bmod8$ | Least $T$ consistent with these bounds |
|---|---:|---:|
| $75364\to83741$ | 7 | 3223 |
| $75364\to83743$ | 1 | 3225 |
| $75365\to83741$ | 0 | 3224 |
| $75365\to83743$ | 2 | 3226 |

These are lower constraints, not an upper time bound. Work 140 and larger were not searched in this update. Local controls in the bracket replays actually realize work 20, 44, 68 and 92 with native finite Tests at appropriate bookends, so none of these exclusions applies to an arbitrary local class switch.

## 2. One thousand deep-corridor edges force a wall; the gain alone forces only 34

Consider a stay of 1,000 consecutive physical edges with all heads in $[83000,83104]$, old 3 and 317, cap $+3$, and the owner p317 small-prime avoidance and quotient roughness. The relevant non-3 small primes are 5,7,11,13. No initial absence of 23 or 31 is assumed. By the end of the stay a cap-three continuation that remains in the owner level cannot reach the minimum gain endpoint 83739.

Here are the trigger walls; the listed consecutive heads are forbidden by the indicated old primes in the same order:

| Trigger | Wall | Divisors |
|---|---|---|
| Old 23 and current head at most 83052 | 83053–83055 | 23, 317, 3 |
| Old 19 | 83370–83372 | 3, 317, 19 |
| Old 53 | 83369–83371 | 53, 3, 317 |
| Old 31 and old 29 | 83576–83578 | 31, 3, 29 |
| Old 23 and old 17 | 83604–83606 | 3, 23, 17 |

A cap-three path staying in the owner level cannot jump a three-cell wall from below; fee one keeps the divisors old. For the internal 23-wall the head is already below it on triggering. If old 23 is present without a trigger, the deep interval narrows to $[83056,83104]$. Descending later below its wall is a trigger, not a reset.

The exact certificate records the flags (old 23, old 31), which are monotone. In a no-trigger phase it marks only primes forced absent by the applicable walls. In phase 00 the mod-29 coordinate permits zero as well as nonzero residues. Count an edge against its source flags, allowing flag changes at the target.

| Flags | Deep range | Extra old-prime head exclusions | Extra absence at sources, beyond rough primes | Maximum no-trigger edges |
|---|---|---|---|---:|
| 00 | 83000–83104 | none | 23,19,31 | 478 |
| 01 | 83000–83104 | 31 | 23,29,19 | 341 |
| 10 | 83056–83104 | 23 | 19,31,17,53 | 254 |
| 11 | 83056–83104 | 23,31 | 19,29 | 180 |

The certificate first uses head-pair vertices and triple arcs, then adds literal residue transfers as above. Refine only cyclic strongly connected components (SCCs). Any path visits an SCC in one contiguous visit, so a longest weighted path in the condensation bounds the total number of physical edge-vertices, including all transients. An acyclic singleton has weight one. In the final phase-00 cyclic component the internal arcs project exactly onto a 32-edge cycle with distinct oriented edges. Its two forbidden three-edge windows are:

| Consecutive heads | Divided source prime | Required $B_z$ | Candidate $B_y$ | Final backward discriminants |
|---|---:|---:|---|---|
| $83071,83042,83033,83024$ | 43 | 9 | 9,34 | 30,3 |
| $83095,83098,83077,83078$ | 83077 | 83076 | 5914,77163 | 10864,73095 |

For $x\to y\to z\to c$ with $r\mid z$ but $r\nmid xy$, the actual port requires $B_z=-c$, and pulling back gives $B_y^2+zB_y-yB_z=0$ and $B_x^2+yB_x-xB_y=0$. Both final discriminants in each row are nonsquares. The forbidden starts in that oriented cycle are phases 28 and 24, so at most 27 edges precede the next forbidden start and a legal visit has at most 29 edge-vertices. Its assigned weight gives the 478 bound above. The two possible chronological flag orders are subchains of $00\to01\to11$ and $00\to10\to11$ (including simultaneous arrival). The larger count is $478+341+180=999$. Hence one genuine 1,000-edge deep stay must trigger a wall. We do not claim the 999 bound is attained or count separated visits as one stay.

By contrast, positional forcing for a gain band yields only **34** edges wholly in the deep interval. From the last head below 83000 to the first later head above 83104, the first inside head is at most 83002 and the last at least 83102; the cap forces $\lceil100/3\rceil=34$ inner edges. This positional bound is attained by the native finite passage

    82999 -> 83002 -> 83005 -> ... -> 83104 -> 83107,

including the actual crossing $83053\to83056$. It has 36 total edges and one further raw lookahead 83110. The replay builds one exact positive seed by CRT: at each prime of the actual heads and at all guard primes use one digit beyond the total valuation of the denominating source heads, with $B_0=-3$ except $B_0=0$ at 3 and 317. The local $-3$ shadow gives integral least odd label, preserves the residue through true division, and keeps the required proposed next head coprime to the denominator; the replay verifies all 57 coordinates and expands the first six whole rows. No 17,19,23,29,31 or 53 becomes old in this passage. The included terminal-center estimate with the one genuine lookahead supplies a common strict finite Test through the preceding ranks; it does not assert a test beyond the needed lookahead. This control has gain 108 and no class-changing Turn, so it is not a complete owner band and does not prove the absence of some stronger nonlocal residence argument.

## 3. Recrossing many times is native, but it can capture a wall

Let the repeated eight-edge physical word be

    83089, 83092, 83095, 83098, 83101, 83098, 83095, 83092, 83089.

For each finite positive lap count there is a single positive reduced integer seed following all its laps. Separate seed choices can then make the literal final exit $83101\to83104$ or $83101\to83000$ after climbing back to the crest. All exhibited rows are cap-three, unit-fee, old 3 and 317, in the actual p317 level and obey the pointwise rough/avoidance and local cubic guards. The two outgoing options are not assigned to one fixed integer.

The proof uses the exact polynomial transports $B\mapsto B(B+c)/h$ at unit coordinates. The ordinary odd divided-head primes are $5,16619,20773,41549,83089,83101$. At a divided head, replace the incoming denominator by $h q-c$ and solve the actual port-to-port polynomial for the label $q$; the supplied residues are simple roots, so the cyclic digits lift together. At 2 the input ball $B\equiv19\bmod128$ is invariant: source valuations sum to 6, while valuations of the true numerator derivatives sum to 10, so one lap increases its precision by four. The replay checks this chart with actual division. At the changed crest port 83101 the final outgoing targets use simple label roots 12298 and 6640, respectively, propagated backward through the same actual earlier crest phases. Source valuations consume only their counted precision. CRT assembles one integer for each finite selected schedule rather than separate choices along the rows. The one-lap control has eight checked strict raw Test ranks. The code also gives two literal 37-row exit seeds and verifies a 2,805-edge finite control using modulus arithmetic and the integer induction; that duration alone is not owner gain or the owner Turn count.

Yet after four actual laps, both 29 and 31 are necessarily old regardless of the initial residues. Each head is a unit at those primes, and iterating the literal eight-edge field transport from the whole field yields fourth image $\{0\}$ at each. These primes with old 3 forbid 83576–83578, below any p317 gain endpoint. Thus these recrossing controls genuinely prevent an upper gain by any future continuation staying in the level with cap three. Leaving the level and later erasing the primes remains possible in principle; no such return or fixed infinite recrossing has been established. The constructed seeds can keep 19,23,47 absent, showing why the identities of the captured primes matter.

One additional exact comparison: after at least four laps and the same upper exit, the summed full-field collision debt at unit primes $19,23,29,31,47$ is 140 regardless of the finite lap count. This holds because the sets stabilize and the collision count for a unit quadratic is the number of pairs $b\leftrightarrow-c-b$, which telescopes with the loss of distinct classes. Work nevertheless equals 24 times the lap count. For 9,232 and 9,233 laps the integer signed-energy differences $A-E$ are $96$ and $-120$, respectively, with $A=83104^2-83092^2$ and $E=\sum_i(h_{i+2}-h_i)^2$. These are actual finite schedules furnished by the same CRT theorem; the energy replay certifies their integer values, not giant expanded denominators. A scalar collision count is not an actual work budget. The captured-prime wall, not the scalar debt, excludes the later gain in these examples.

## Exact replays

Each is dependency-free JavaScript (Node with BigInt). From this directory run:

    node replay-work20.js
    node replay-work44.js
    node replay-work68.js
    node replay-work92.js
    node replay-work116.js
    node replay-corridor.js
    node replay-rapid-transit.js
    node replay-recrossings.js

These scripts distinguish complete finite modular projections used for exclusion from native integer or CRT-lifted witnesses. They do not certify an unrestricted recurrence, an exact minimum band length, or any claimed Lean result.
