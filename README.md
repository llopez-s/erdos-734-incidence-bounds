# Weighted incidence bounds for block-size multiplicities

[Read the paper (PDF)](weighted-incidence.pdf) · [LaTeX source](weighted-incidence.tex) · [Lean proof of the finite incidence criterion](Weighted.lean)

**Partial result on [Erdős problem 734](https://www.erdosproblems.com/734), 24 December 2026.** A proper pairwise balanced design on $n$ points covers every pair exactly once with blocks of integer sizes from $2$ through $n-1$. Write $M$ for the largest number of blocks having any single size. Every such design satisfies

$$
M \ge 3\sqrt{n} - 2\sqrt{6}\,n^{1/4} + 16/3 - O(n^{-1/4}).
$$

For resolvable designs the constant term increases to $25/3$. The full question of whether designs with $M=O(\sqrt n)$ exist for all sufficiently large $n$ remains open in this work.

**Companion paper on symmetry.** [Point-transitive designs on a fourth power of a prime](prime-fourth/README.md) reduces the square-window construction at those orders to one possible Sylow group. The result is conditional and leaves that group open.

**Dense restrictions.** [New paper and code](dense-restrictions/README.md) give the sharp order for arbitrary dense restrictions of designs with a transitive abelian group, a divisor bound for any transitive parent, and a reduction at prime fourth powers even if the retained points break all symmetries.

**Ranks of block-count tables.** [The three papers and scripts](block-tables/README.md) give necessary rank growth for every pair of balanced labelings, a sharp dimension bound for binary matrix games and matching constructions for fractional pair covers. The general existence question for unweighted designs remains open.

**Full automorphism group.** [The proof and two checks](automorphisms/README.md) give an alternative proof of the bound for all fixed $C$, also proved earlier by [Tony Montero Canete](https://github.com/mocca95/erdos-734-symmetry/blob/ccfe613bf995f5fe2a33f796b9ed96ca2a1749da/symmetry.tex). If $M \le C\sqrt n$ then the full automorphism group has order $O_C(\sqrt n)$. The existence question remains open for small groups.

**Local pair counts.** [New construction and checks](local-counts/README.md) give the target size multiplicity for all sufficiently large orders, bounded pair multiplicities and exact partner counts against each full cell of a partition. Pairwise uniqueness remains open.

**Transversal blocks.** [Candidate columns and finite checks](candidates/README.md) show that on the square, sufficiently large designs built from completed columns with an invariant candidate law have at least $4\sqrt n$ blocks of some size. This includes columns obtained from group actions on labels.

**Exact coverage within cells.** [The paper and exact checks](sections/README.md) give sharp orders for a random family covering every pair once in expectation and all pairs within a partition exactly. In particular the target for comparable numbers of rows and labels is impossible with translated linear maps over fields of growing order.

**Quadratic evaluations.** [The paper and finite checks](evaluations/README.md) classify dense exact designs made from whole evaluation fibres of binary quadratic forms in characteristic two. They exclude selection by argument at this scale in odd characteristic. A separate theorem gives an extremal bound for intersecting families in the classical Laguerre plane of large even order.

**Two systems of translates.** [The proof and checks](translates/README.md) give the sharp order $n^{3/4}$ for arbitrary fragments of translates of a difference set and its negative on a positive-density point set. Approximate difference sets and losses of pairs admit a quantitative version.

**Binary incidence arrays.** [The proof and certificate](wedge/README.md) exclude splitting two complementary lists of binary graphs into large blocks on any positive-density point set. The obstruction already occurs on a space of dimension six and forces $\Omega(n^{5/4})$ blocks of one size in the stated class.

**Quadratic graphs over primes.** [The proof and checks](coefficients/README.md) exclude arbitrary fragments of graphs $Y=ax^2+bx+c$ using any $O(p)$ coefficient pairs $(a,b)$ over the prime field of order $p$. This applies on the full plane and on dense sets with asymptotically equal row counts, including exact designs with $o(p^4)$ pairs on exceptional blocks.

**Frobenius graphs and local counts.** [Four papers with reproducible checks](fragments-and-counts/README.md) give a power bound for arbitrary fragments of $Y=ax^{p^r}+ix+c$ with few $a$ and $2<p^r<q$, a sharp order for two affine planes, explicit powers for translated constructions, and a restriction on predicting local counts in any design at the target scale.

## What the proof establishes

- Section 2 reduces all nonnegative weighted incidence inequalities to a one-variable minimization. A finite list of profiles gives the exact answer for the relaxation with real multiplicities when the last size has capacity at least two.
- Sections 3–5 give the asymptotic lower bound, including the integer correction for fixed positive exponents in the weighted problem.
- Section 6 identifies the next oscillating term for the unweighted relaxation. Outside at most $O(\sqrt N)$ orders up to $N$, it predicts the minimum integer cap in that relaxation exactly after taking the ceiling.
- Section 7 uses the actual intersection graph to obtain a fractional colouring bound and a stability statement for near-extremal designs.

**What the test cannot decide.** At $n=100000$, every design must have $M\ge867$. An integer list with cap 867 passes the tests. It has 748 entries of size 326 and 867 entries of each size 2 through 325, except that sizes 291, 20 and 6 have one fewer each. These 281653 sizes give the correct pair count. Constructing blocks with those incidences is a separate problem.

**Attribution update, 24 December 2026.** [Bennet Luis Koch, version 2.0 of 12 December 2026](https://doi.org/10.5281/zenodo.25134586), Theorem 1 and [Supplement §6](https://zenodo.org/records/25134586/files/Erdos_734_Supplement.pdf#page=9), already gives the displayed unweighted bound, the optimized nonnegative weight test, and the initial-segment comparison for actual designs. His Theorem 4 also constructs lists for all large orders under two-block consistency tests. The [portal review of the original note](https://erdosproblemaday.com/submission/56ghf6) brought this prior work to our attention. The revised paper credits it. The original, unchanged version remains [here](https://github.com/llopez-s/erdos-734-incidence-bounds/tree/30c326cbb3c925e94c4c218ce5db95a0a07cced0).

The refinements here include the clipped comparison for unrestricted proper size lists, the oscillatory correction and the integer threshold for the weighted incidence test, the lower-order terms and rounding correction for the power-weighted caps studied by [Kawane, v2](https://doi.org/10.5281/zenodo.25365165), and the fractional colouring and resolution bounds. [Davis](https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/profiles/) also gives the leading constant 3. An [earlier note on sloped quadratic families](https://github.com/llopez-s/erdos-734-sloped-designs) treated designs with extra coordinate hypotheses. The lower bound above applies to arbitrary proper pairwise balanced designs.

## Reproduction

Use Python 3.10 or later. Run from this directory. The first two commands use only the standard library.

```sh
python -B finite.py
python -B moment.py
python -m pip install sympy==1.14.0
python -B algebra.py
```

- `finite.py` compares the exact cut calculation to all vertices in 54 small tests. It also checks the explicit list above, the positive gap $2499925000/2499925001$ at cap 866, and the negative gap after repair at cap 867. The minimum over caps uses inclusion of feasible sets. Its helpers `bound(n)` and `oracle(n,cap)` are intended for integer $n\ge4$ with rational caps at least two.
- `moment.py` checks 3002 small profiles and rejects six invalid inputs. It tests a greedy integer repair for a separate sample of 907 orders. A failed repair at a given cap leaves open the possibility of a different list at that cap. The real-offset column and scaled remainders are floating-point diagnostics. Exact comparisons use rational arithmetic. The prefix helpers assume integral $n\ge3$ and enough capacity to meet the pair count.
- `algebra.py` checks identities in the coefficient calculations. Asymptotic error estimates are justified in the paper.

The file `Weighted.lean` was checked with Lean 4.37.1 and [Mathlib at this revision](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). In a Mathlib checkout at that revision with dependencies available, run

```sh
lake env lean /absolute/path/to/Weighted.lean
```

The three printed axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. Lean covers the weighted inequality and its equivalence with the scalar constraint for finite lists. The clipping algorithm, asymptotics, rounding and stability arguments are written proofs.

For the PDF, run `tectonic --untrusted weighted-incidence.tex` with Tectonic 0.17.0. The distributed PDF is included for convenience.

## Disclosure

The mathematical argument, text and programs were generated by OpenAI Codex (GPT-6) at the request of Lidia López Sanz. Separate AI agents performed internal adversarial checks. No independent human review, acceptance or priority determination is claimed.
