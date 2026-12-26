# Arbitrary fragments on Frobenius graphs and local block counts

Four research notes on [Erdős problem 734](https://www.erdosproblems.com/734), 26 December 2026. **Partial results. The general existence question remains open in this work.**

For a family of blocks let $b_s$ be the number of blocks of size $s$. We use

$$
W=\max_{j\ge 1}\frac{1}{2j+1}\sum_{j^2\le s<(j+1)^2} b_s
\ \le\ M=\max_s b_s ,
$$

where $j$ is an integer. The problem asks for a proper pairwise balanced design on every sufficiently large number $n$ of points with $M=O(\sqrt n)$. The weaker condition on $W$ occurs in [Davis's restriction criterion](https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/windows/).

## 1. Arbitrary fragments on Frobenius graphs

[Main paper, 11 pages](layers.pdf) · [LaTeX](layers.tex) · [Exact finite checks](layers_check.py)

Let $q=p^m$, $2<\sigma=p^r<q$ and $P\subseteq\mathbb F_q^2$ have density $\rho>0$. Consider any packing on $P$. For each block, keep one subset, possibly empty, contained in one graph

$$
Y=a x^\sigma+i x+c,\qquad a\in\mathcal A,\quad i,c\in\mathbb F_q .
$$

Any number of blocks can use a graph. Let $U$ be the original number of uncovered ordered pairs of distinct points. Let $\epsilon q^4$ be the total number uncovered after taking the subsets. For some absolute $\theta>0$ the theorem gives

$$
\max(2,\rho^{-1},|\mathcal A|,W/q,U/q^3)
\gg \min(q,\epsilon^{-1})^\theta .
$$

Thus with positive density bounded below, boundedly many $a$ and $O(q^3)$ total missing pairs, some size occurs $\Omega(q^{1+\theta})$ times. Even a vanishing fraction of exceptional pairs in a completed design forces $W/q$ to tend to infinity under the same density and coefficient assumptions.

The proof treats arbitrary domains and arbitrary variation with $c$. Sections 3 and 4 count intersections of Frobenius relations and estimate a fourth moment using the finite Heisenberg group. Section 5 uses the original packing to control errors from discarded incidences. The case $\sigma=2$ belongs to earlier work on [polynomial layers](https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/polynomial-layers/) and [mixed quadratic graphs](https://github.com/llopez-s/erdos-734-sloped-designs/tree/f94edb18749e2613340a053a5fdc42b5bd15b31c/mixed).

## 2. Two affine planes related by Frobenius

[Paper, 6 pages](planes.pdf) · [LaTeX](planes.tex) · [Exact finite checks](planes_check.py)

Use the two graph types $Y=ax+c$ and $Y=b x^{p^r}+d$ with $1\le r<m$ on a set of density $\rho\ge\rho_0>0$. Here both slopes vary freely. For total loss $\epsilon q^4$ as above with $\epsilon\le\rho_0^2/2$,

$$
W\gg_{\rho_0}\frac{q}{q^{-1/2}+\sqrt\epsilon}.
$$

The order $q^{3/2}$ at loss $O(q^3)$ is attained by dense restrictions, even with both systems represented. Section 3 gives a linear loss term for a bounded number of systems with sufficiently large fixed fields of the relative automorphisms. That dependence on the loss is sharp for packings in the indicated range.

## 3. Explicit powers for translated graphs and a lifted example

[Paper, 7 pages](frobenius.pdf) · [LaTeX](frobenius.tex) · [Checks](frobenius_check.py) · [Four finite witnesses](three_nets_witnesses.json)

Over binary fields the first model uses one domain per $(a,b)$ in $Y=ax^{2^r}+bx+c$, all vertical translates, and all rows on a positive proportion of the row set. The number of $a$ is bounded. Exactness implies $W\gg q^{1+2/69}$. In the second model each column cuts the rows into two parts. It has $d$ extra labels with arbitrary permutations and $|\mathcal A|-d$ odd, $1\le d\le|\mathcal A|$. Exactness implies $W\gg q^{1+1/57}$. The final section supplies an infinite family with exact pair coverage in the second model. It has $2q^2$ blocks of size $q$. The paper explains which endpoint cases were already known.

## 4. Polynomial descriptions of local block counts

[Paper, 5 pages](packet-polynomials.pdf) · [LaTeX](packet-polynomials.tex) · [Finite examples](packet_check.py)

In any design with $W=O(\sqrt n)$, sort blocks by size and take $\asymp\sqrt n$ consecutive groups of the same length $\asymp\sqrt n$. Give the groups common labels from a dense subset of a vector space over a fixed prime field. A positive proportion of points cannot have their group counts predicted up to a vanishing fraction of errors by boundedly many polynomials of bounded degree with arbitrary decoding, even if the predictors depend on the point. The proof gives a finite-support conclusion for column means of more general integer matrices.

## Reproduction

Run in this directory with Python 3.10 or later using the standard library. Keep assertions enabled. The first script imports the field arithmetic from the second. The third reads the JSON file.

```sh
python -B layers_check.py
python -B planes_check.py
python -B frobenius_check.py
python -B packet_check.py
```

The scripts check finite identities and examples, including exact counts with character sums represented by integer coefficients. The asymptotic arguments are in the papers. To compile a paper, run Tectonic on the corresponding source, for example `tectonic --untrusted layers.tex`.

## Disclosure

The mathematical arguments, text, programs and internal adversarial checks were generated by OpenAI Codex (GPT-6) at the request of Lidia López Sanz. No human peer review, acceptance, formal verification or priority determination is claimed.
