STATUS: BREAKTHROUGH_PARTIAL

# Erdős 282 — direct odd greedy termination

**The full conjecture remains open.** I obtained stronger unconditional termination bounds for both requested slices, an exact-length construction for every numerator at least two, and a restriction on every possible infinite unreduced path. I did not prove termination for every odd denominator in either slice or find a nonterminating input.

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean audit](verification/lean.log) · [Independent arithmetic check](verification/independent.log)

## Certified coverage

The bound counts choices, so choice 22 corresponds to index 21 of the upstream remainder. The denominators are positive and odd. The reduced row restricts to $3\nmid b$.

| Input | Prior guarantee | New classes per population period | New guarantee | At most |
|---|---:|---:|---:|---:|
| $2/b,\ b>2$ | 20/21 | 586050104869750 / 586204402533750 | 99.9736785% | 22 choices |
| $3/b,\ b>3$ | 61/63 | 293022075561915 / 293102201266875 | 99.9726629% | 21 choices |
| $3/b$ reduced | 20/21 | 195321341806290 / 195401467511250 | 99.9589943% | 21 choices |

These are exact counts for **sufficient periodic conditions**. They give lower bounds on the proportions that terminate. Lean proves the counts on every whole number of periods in the nonnegative integers. Restricting to the proper fractions removes only finitely many inputs. The common periods of the two sieves are 1172408805067500 and 586204402533750.

All local declarations are in `OddGreedy.Descent`. The direct upstream theorems are [two_termination and three_termination](lean/Density.lean). They prove eventual equality to zero for `Erdos282.greedyUnitFractionRem` with deletion. The same file proves periodicity and `two_covered`, `three_covered`, `three_reduced_covered`. [Refinement.lean](lean/Refinement.lean) checks that the entire new exceptional set is contained in the corresponding old one. The earlier proofs are imported from read-only reference sources.

## Why the old exceptions survived

The exact complements of the supplied coverage predicates factor as follows. Each row requires all four conditions.

| Input | Dyadic | Modulo 9 | Modulo 5 | Modulo 7 |
|---|---|---|---|---|
| $2/b$ | 3 modulo 4 | 7, 8 | 1, 3, 4 | 1, 2, 3, 5, 6 |
| $3/b$ | 1 modulo 2 | 8 | 2, 4 | 1, 2, 4, 5, 6 |

Writing $B_k$ for the denominator at raw numerator $k$, these inputs climb successively to 7, with $7\nmid B_7$. At 7 the initial residue 2 modulo 7 for $2/b$, or 5 modulo 7 for $3/b$, yields the route $7,2,1,0$. The other old exceptions go to 8. This split is reproduced by the independent backwards calculation. The formulas `old_two` and `old_three` identify the products with the old predicates in Lean.

The new proof uses the exact equation $ay=b(b+c)$ and $b+c\equiv a\pmod{2a}$ at a positive step from $(a,b)$ to $(c,y)$. A local calculation with the quadratic's linear coefficient preserves enough dyadic information to force the increases through 8 and 16 on the corresponding paths. It avoids expanding the whole trajectory. [Orbit.lean](lean/Orbit.lean) connects the integer steps to the changing upstream set, and [Local.lean](lean/Local.lean) proves soundness of the arithmetic checker.

After $24-a$ choices, a nonzero remainder for $a=2,3$ requires one of three raw prefixes. Each list starts with $a$, and dots mean increments by one.

1. $a,\ldots,23,24$
2. $a,\ldots,21,28$
3. $a,\ldots,17,26,51$

[Branches.lean](lean/Branches.lean) and [Boxes.lean](lean/Boxes.lean) prove this implication. [Masks.lean](lean/Masks.lean) gives the corresponding necessary local tests and defines `Exceptional2` and `Exceptional3`. [Counting.lean](lean/Counting.lean) proves the CRT count by bijection. Rows 0 and 1 separate modulo 343 and row 2 separates from both modulo 17. No enumeration up to the common period is used. The implications run from survival to the tests. Membership alone makes no assertion of indefinite survival.

## Why a fixed depth cannot close the problem

For any $a\ge2$ and prime $p>a$, put $M=2\operatorname{lcm}(1,\ldots,p-1)$. The whole progression
$$
 b>2a,\qquad b\equiv-1\pmod{M^2},\qquad p\mid b
$$
consists of odd denominators coprime to $a$ with **exactly $p-a+1$ choices**. The formal value $-1$ is fixed by $B\mapsto B(1+(B+1)/k)$. At a positive jump of size $j$, the quantity $(k-j)(B+j)$ increases by the square $(B+j)^2$. This preserves a square modulus across all the divisions. For $j=1$ the chosen prime forces a final unit fraction at numerator $p$. See [Ladder.lean](lean/Ladder.lean).

[Obstruction.lean](lean/Obstruction.lean) proves two consequences.

- `deep_exceptions` gives terminating inputs of arbitrarily large exact length in **each** new exceptional set, even subject to $H\mid b+1$ for any prescribed $H>0$.
- `no_modular_descent` applies to any well-founded relation on potential values. Suppose for each numerator the potential is constant on all sufficiently large denominators in some congruence class of $-1$, with modulus and cutoff allowed to depend on that numerator. For arbitrarily large fixed starting numerators, every finite horizon then admits arbitrarily large terminating inputs with no decrease from the initial value during that horizon, even on the reduced states.

The starts vary with the horizon. This obstruction leaves open potentials using unbounded denominator information or waiting times depending essentially on the denominator.

## Global descent and the remaining gap

[Progression.lean](lean/Progression.lean) proves that **the range of the unreduced numerators of an infinite proper path contains no infinite arithmetic progression**, even with the occurrences in arbitrary order. For each fixed $j>0$,
$$
 W_i=\gcd(b_i,j a_i),\qquad W_i\gcd(j,d_i)\mid W_{i+1}.
$$
If the range contained every term of $u+nj$, every $W_i$ would divide $j^2$ by considering two consecutive terms occurring later. Hence $j^2-W_i$ descends until a choice coprime to $j$ appears. This choice divides every later denominator. CRT supplies a later progression term divisible by the choice, contradicting $W_i\mid j^2$ there. The theorems `progression_free`, `hits_progression_free` and `erdos_282_iff_progression_free` connect the restriction to the full upstream target through the supplied power-test reduction. Only the target's type is used.

The argument excludes an endless climb by one. It allows bounded words and unbounded paths changing increments while omitting terms of every progression. In particular it does not exclude the surviving bounded cycles in the previous ceiling analysis. The three finite prefixes above still have uncontrolled continuations on individual integer inputs. Closing that gap or constructing one infinite integer orbit is the outstanding problem.

## Reproduction

The clean verification used Lean 4.33.1 and upstream commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. It rebuilt the two direct reference modules and all 11 local modules with warnings treated as errors. The source scan passed. All **164 named declarations**, including **125 theorems and lemmas**, passed the dependency audit. The axiom union was exactly `[propext, Classical.choice, Quot.sound]`. The [audit log](verification/lean.log) records signatures, hashes and checks. Every Lean invocation used `flock /tmp/math-sprint-lean-build.lock`. Build outputs stayed in this workspace.

Run these commands from the workspace root in the supplied environment.

```bash
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
verification/verify.sh > verification/lean.log 2>&1
python3 -B verification/independent.py > verification/independent.log
verification/paper.sh > verification/paper.log
```

[verify.sh](verification/verify.sh) checks the upstream revision and source, reproduces the generated files byte for byte and uses an empty temporary build directory. It reads the supplied `ref-synthesis-odd/.lean` dependencies via the prior direct-slice workspace. The [independent verifier](verification/independent.py) recovers each local mask by exact prime-power preimages without the generator's precision hints. [paper.sh](verification/paper.sh) runs pdfLaTeX twice and checks for warnings and box overflow.

The three read-only prior workspaces under `<PRIOR_WORK_ROOT>` were `wsl-gemini-20261221-lane3-odd-global-slices`, `wsl-codex-core-odd-20261220` and `wsl-gemini-20261221-lane2-odd-ceiling40`. The local contributions concern direct input classes, exact lengths and raw-word restrictions. They make no further ceiling or transcendence claims.
