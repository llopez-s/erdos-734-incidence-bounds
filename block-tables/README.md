# Ranks of block-count tables

**Partial result for [Erdős problem 734](https://www.erdosproblems.com/734), 24 December 2026.** The existence question for unweighted designs remains open in this work.

| Paper | Main result | Files |
|---|---|---|
| [The ranks of tables of block counts in pairwise balanced designs](block-tables.pdf) | Rank lower bounds for every pair of balanced labelings | [Source](block-tables.tex) · [Checks](block_tables.py) |
| [Realizing rational values by small binary matrix games](rational-games.pdf) | Matching upper and lower bounds on both dimensions for a prescribed value in a compact subinterval of $(0,1)$ | [Source](rational-games.tex) · [Checks](rational_games.py) |
| [Sharp ranks for fractional pair covers](fractional-tables.pdf) | Exact pair weights and integer size multiplicities at both rank orders | [Source](fractional-tables.tex) · [Checks](fractional_tables.py) · [Large cases](compressed_tables.py) |

## What a design would require

Let $q=\sqrt n$. In a proper pairwise balanced design on $n$ points, suppose each block size occurs $O(q)$ times. Label the points in two ways, each with about $n^{1/4}$ labels and with classes as equal as rounding permits. Use these same labels for all blocks. The two partitions need not be independent.

For each block make a table of the number of its points in every label pair. Almost all these tables must have real rank $\Omega(\log\log n)$. The lower bound rises to $\Omega(\log n/\log\log n)$ for bounded entries. The bounds survive polynomially small mean squared approximation error. If a positive fraction of tables have bounded entries and bounded rank, some size must occur $\Omega(n^{2/3})$ times. The theorem also treats [size windows](https://itsdavis.com/solved-conjectures/results/erdos-block-size-multiplicity/windows/).

The first paper proves these statements without using either companion. It uses incidence identities, sparse probability vectors that preserve a specified mean, and a count of the possible values of small integer matrix games. This is a different matrix from the point-by-size incidence matrix in [Koch, Supplement §8.3](https://zenodo.org/records/25134586/files/Erdos_734_Supplement.pdf#page=14). It remains possible that a design has high ranks for every such choice of labels.

## Why the hypotheses matter

For $n=s^4$ and $q=s^2$, put $q$ points in each cell of an $s$ by $s$ array. On the size interval $[2q/3,3q/4]$ both rank orders are attained by **fractional** covers. Every point pair receives total weight exactly one. The total weight at each size in that interval is an integer of order $q$. The bounded-entry version uses only 0, 1 and 2. A separate example shows why allowing sizes as large as $n-1$ changes the fractional question.

The fractional construction is a probability law for each size. It does not show how to choose individual blocks that cover every pair exactly once in the same realization. It also does not impose the two-block consistency conditions of [Koch, Theorem 4](https://doi.org/10.5281/zenodo.25134586).

The binary game paper proves an independent result. For a reduced $a/b$ in a fixed compact subinterval of $(0,1)$ one can equalize all row and column payoffs at $a/b$ in a binary game with $O(\log b/\log\log b)$ rows and columns. Determinants give the matching order for each dimension. The paper includes the hypergraph interpretation, references for earlier existence results and simpler examples meeting only aggregate size and margin conditions.

## Reproduction

Run in this directory with Python 3.10 or later, standard library only. Compile the papers with Tectonic.

~~~sh
python block_tables.py
python rational_games.py
python fractional_tables.py
python compressed_tables.py
tectonic --untrusted block-tables.tex
tectonic --untrusted rational-games.tex
tectonic --untrusted fractional-tables.tex
~~~

* The first script checks 664 sampling outcomes on 24 tables, 1,241 matrix games with primal and dual certificates, 80 box saddle examples with rational bounds on the square root, 28 ordered-mass cutoffs and variance identities in five finite designs.
* The second checks five rational encodings, 31 games before circulant expansion, 252 small circulants, 10,001 exact pair budgets and 808 diagonal tables. The large binary matrices are represented implicitly.
* The third checks 510 triangular games with up to six retained terms, including 102 tests of the first circulant expansion in compressed form. It tests rounding, total correction and all four pair orbits on 31 small mixtures. The mixtures use small circulants and choose enough disjoint pairs to reach the required variance increase. It also verifies 50 examples for the large-size exception.
* The fourth works with multiplicities of identical rows and columns. It tests the triangular games with the circulant expansion, rounding, correction, margin changes and four pair orbits for 150 mixtures on 300 tables at $s=2^{64},2^{96},2^{128},2^{256},2^{512}$. It certifies the cutoff with rational bounds for the logarithm. These examples do not give a general threshold.

These programs test finite identities and examples. The asymptotic arguments are in the papers. [SHA256SUMS](SHA256SUMS) records the source files, scripts, this page and the PDFs as published. Recompiling the PDFs can change their byte representation.

## Disclosure

The mathematics, text and programs were generated by OpenAI Codex (GPT-6) at the request of Lidia López Sanz. Separate AI agents performed internal adversarial checks. No independent human review, acceptance or priority determination is claimed.
