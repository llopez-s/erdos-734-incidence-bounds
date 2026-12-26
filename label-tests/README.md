# Tests for extending partial label assignments

A supplement to [Local pair counts](https://github.com/llopez-s/erdos-734-incidence-bounds/tree/8e38e710a2134e7fc797ec2f87b9dc9496b236b0/local-counts) for [Erdős problem 734](https://www.erdosproblems.com/734), 26 December 2026. The problem asks for proper pairwise balanced designs on all large orders $n$ with only $O(\sqrt n)$ blocks of each size. The earlier construction gets the totals right in every full cell. To obtain an actual design from it one must still give every individual pair multiplicity one. Here we test a possible extension procedure using characters of a finite abelian label group.

## Two necessary bounds

Fix one row of a translation construction. Identify its points with the elements of an abelian group $G$ of order $H$. A seed block meets this row in a set $S_i$ of $t_i$ labels. Develop the seeds by every common translation, counting the blocks with their seed and translation indices. Suppose that each pair in this row occurs at most $\lambda$ times. For an exact design $\lambda=1$.

Choose any $m\ge1$ seeds with $t_i\ge2$ in this row and put

$$
F_i(\chi)=\sum_{x\in S_i}\chi(x),\qquad
U_{\chi i}=\frac{|F_i(\chi)|^2-t_i}{\sqrt{t_i(t_i-1)}} .
$$

Characters include the trivial character. Then

$$
 \operatorname{tr}(U^*U)\ge mH,\qquad U^*U\preceq\lambda H I .
$$

In particular $\operatorname{rank} U\ge m/\lambda$. For $\lambda=1$ the columns are orthogonal with squared norm $H$. If on a common set $\Lambda$ of characters we have $|F_i(\chi)|\le B_i$ with $B_i\ge0$ for all selected seeds, then

$$
 |\Lambda|\left(\sum_i\frac{(t_i-B_i^2)_+^2}{t_i(t_i-1)}\right)\le\lambda H .
 \tag{1}
$$

Here $a_+=\max(a,0)$ and $\preceq$ denotes the positive semidefinite order. For the proof let $D_{gi}$ count ordered pairs of distinct labels in $S_i$ with difference $g$. Its row sums are at most $\lambda$, because each occurrence translates uniquely onto any given ordered pair of that difference. The column sums are $t_i(t_i-1)$. Put $d_i=t_i(t_i-1)$. For arbitrary complex $a_i$, Cauchy–Schwarz gives

$$
 \sum_g\left|\sum_i D_{gi}a_i/\sqrt{d_i}\right|^2
 \le\lambda\sum_{g,i}D_{gi}|a_i|^2/d_i=\lambda\sum_i|a_i|^2.
$$

Also $\sum_g D_{gi}^2\ge d_i$ by integrality. The unnormalized Fourier transform of $D_{gi}$ in $g$ is $|F_i|^2-t_i$. Parseval proves both matrix bounds. Apply the adjoint operator to $1_\Lambda$ and keep the coordinates with $B_i^2<t_i$ to get (1).

A second test uses only integer counts. Suppose $\Lambda$ contains all nontrivial characters of some quotient of $G$ of order $d$, pulled back to $G$. Set $r_i=t_i\bmod d$ in $[0,d)$. Then

$$
 r_i(d-r_i)\le (d-1) B_i^2,\qquad
 \operatorname{dist}(t_i,d\mathbb Z)\le 2 B_i^2 .
 \tag{2}
$$

Indeed if $z_h$ counts the labels of $S_i$ in quotient class $h$, then $d\sum_h z_h^2-t_i^2$ is the sum of the $d-1$ nontrivial squared magnitudes. Its minimum over nonnegative integer counts of sum $t_i$ occurs for counts differing by at most one, giving $r_i(d-r_i)$. This test applies before imposing pair coverage.

## Consequences for the full array in Local pair counts

Use the full $N=s^4$ rows of that paper, for a large prime $s$. We have $H\asymp s^4$. In **every** row there are $s^2$ selected seeds with $t_i\asymp s$ and at least $c s$ distinct values among these counts, for an absolute $c>0$.

To check this, use the first group in Section 2, fix a coordinate $l$ and a row $(x,z)$, and for each of the $s^2$ parameters $a$ take the centre $b=z-ax$. Use the plus sign in the array $Y=[X+4J+V\mid X+4J-V\mid\mathbf1]$ of Section 4. The selected counts are

$$
 t_i=4M_a-4R(x,a)-2s+B_l(a)+4+V_{(x,z),i}.
$$

Here $0.70s\le M_a\le0.80s$, $0\le R\le4$, $|B_l|\le s/4$ and $|V_{(x,z),i}|\le4$. Hence $s/2\le t_i\le2s$ for all sufficiently large $s$. For each of $O(s)$ levels $M_a$ a given $B_l$ occurs only $O(1)$ times. Fixing $t_i$ leaves only boundedly many $B_l$ at each level, so the multiplicity is $O(s)$, proving the claim.

* With bounded pair multiplicities, the selected columns of $U$ have rank $\Omega(s^2)$. Only $O(s^2)$ of the $H\asymp s^4$ characters can have all selected magnitudes at most $\sqrt{s/4}$, by (1).
* If all nontrivial characters of a common quotient of order $d$ have all selected magnitudes at most $B$, then $\min(d,s)\ll 1+B^2$. Indeed the number of possible counts in $[s/2,2s]$ within $2B^2$ of $d\mathbb Z$ is $O((1+s/d)(1+B^2))$ by splitting into periods. Compare with $cs$ and apply (2). In particular, bounded $B$ permits only bounded quotient order.

The second conclusion also holds for any fixed positive integer multiple of these centre counts with uniformly bounded integral perturbations, since the range is still of length $O(s)$ and there are still $\Omega(s)$ distinct counts. This rules out iterating a prescription with uniformly bounded nontrivial character sums on the **whole** growing quotient. The test needs the bound on all nontrivial products of generator characters. A bound on the generators alone is a different hypothesis. Neither conclusion rules out general label assignments.

## Checks and scope

Run `python -B label_test.py` using Python 3.10 or later with assertions enabled. [The program](label_test.py) checks the minimum energy in (2) on all 75,581 integer count vectors with $1\le d\le8$ and $0\le t\le10$. It checks the Gram calculation via integer difference matrices and the character bound for 99 families on elementary abelian groups of orders 9, 27 and 81, where squared magnitudes are integers. The argument above is independent of the program.

The work, code and adversarial AI reviews were generated by OpenAI Codex (GPT-6) under the direction of Lidia López Sanz. These applications of Parseval and Cauchy–Schwarz carry no claim of priority, human review or a solution of the general problem.
