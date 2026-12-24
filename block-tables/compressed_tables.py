"""Finite checks for the unrestricted construction of fractional pair covers.

Run with Python 3.10+ and assertions enabled. Use the actual sparse game in
fractional_tables.py, then work with multiplicities of identical copies.
This tests 150 prescribed sizes at five powers of two divisible by 1024.
It checks both tables, the corrections, and the final four orbit probabilities
using rational arithmetic. It does not certify the asymptotic bounds, compute
matrix ranks, or couple the resulting laws into an unweighted design.
"""

from collections import Counter
from fractions import Fraction as Q
from math import ceil, floor, isqrt

if __package__:
    from .fractional_tables import triangular
else:
    from fractional_tables import triangular


M = 512
PAIRS = 1000


def cutoff(power):
    """Certify floor(s/log(s)) for s = 2**power using bounds on log(2)."""
    # log(2) = 2 atanh(1/3). The ratio of successive terms is below 1/9.
    length = power // 3 + 10
    lower = sum(Q(2, (2*i+1)*3**(2*i+1)) for i in range(length))
    first_missing = Q(2, (2*length+1)*3**(2*length+1))
    upper = lower + Q(9, 8)*first_missing
    s = 1 << power
    N = floor(s / (power*upper))
    assert N == floor(s / (power*lower))
    return N


def rounded(masses, total):
    """Round all M*H copies of a type alike when s = total*M*H."""
    counts = [floor(v*total) for v in masses]
    deficit = total - sum(counts)
    assert 0 <= deficit < len(counts)
    for i in range(deficit):
        counts[i] += 1
    assert sum(counts) == total
    assert all(abs(a - v*total) <= 1 for a, v in zip(counts, masses))
    return counts


def ff(d):
    return d*(d-1)


def orbit_counts(s, k, R, C, F):
    """Count ordered pairs in the four disjoint orbits of a table."""
    q = s*s
    p = Q(k, q)
    same = F*q
    row = q*(R + s*p*p) - k - same
    col = q*(C + s*p*p) - k - same
    counts = (same, row, col, ff(k) - same - row - col)
    assert all(v >= 0 and v.denominator == 1 for v in counts)
    return counts


def check_table(s, k, b, game, H):
    # H=1 gives the lower choice. H=2 doubles the entries on two
    # matching copies and puts zeros between unmatched copies.
    A, x, y, _ = game
    q, n = s*s, s**4
    p = Q(k, q)
    total, rem = divmod(s, M*H)
    assert rem == 0
    X, Y = rounded(x, total), rounded(y, total)

    def circulant_factorial(t):
        # One row in a circulant with row sum t, before repetition.
        d, r = divmod(t, M)
        assert 0 <= H*d <= H*(d+1) < q
        return (M-r)*ff(H*d) + r*ff(H*(d+1))

    # Start with A identically zero, then account for its sparse entries.
    rows = [H*b*total]*len(X)
    cols = [H*b*total]*len(Y)
    base = circulant_factorial(b)
    factorial = M*H*total*total*base
    for (i, j), a in A.items():
        rows[i] += H*a*Y[j]
        cols[j] += H*a*X[i]
        factorial += M*H*X[i]*Y[j]*(circulant_factorial(b+a) - base)
    old = M*H*sum(v*w for v, w in zip(X, rows))
    assert old == M*H*sum(v*w for v, w in zip(Y, cols))

    # Use three different isolated entries of 128, at the end of the game.
    # An off-diagonal block between the last two has a run of b ones
    # per phase, followed by M-b zeros, before the optional doubling.
    assert len(X) == len(Y)
    last = len(X) - 1
    reserve = set(range(last-2, last+1))
    assert {(i, j, a) for (i, j), a in A.items() if i in reserve or j in reserve} == {
        (i, i, 128) for i in reserve
    }
    assert M//2 <= b < b+128 < M
    delta = k - old
    side = isqrt(abs(delta)-1)+1 if delta else 1
    assert side <= min(X[-1], Y[-2])
    # Choose row phase zero and column phase b for additions or phase
    # zero for subtractions. All changed entries start at zero or H.
    full, tail = divmod(abs(delta), side)
    row_delta_sq = full*side**2 + tail**2
    col_delta_sq = tail*(full+1)**2 + (side-tail)*full**2
    if delta < 0:
        factorial += 2*(H-1)*delta
    F = Q(factorial, q)
    row_sq = M*H*sum(v*w*w for v, w in zip(X, rows))
    col_sq = M*H*sum(v*w*w for v, w in zip(Y, cols))
    R = Q(row_sq + 2*delta*rows[-1] + row_delta_sq, q) - Q(k*k, s*q)
    C = Q(col_sq + 2*delta*cols[-2] + col_delta_sq, q) - Q(k*k, s*q)
    assert R >= 0 and C >= 0 and R+C < Q(1, 8)
    if H == 1:
        assert 0 <= F < Q(1, 4)
    else:
        assert Q(3, 5) < F < 2

    # In the third reserve pair phases 0 and M/2. For a run of t >= M/2
    # ones and its opposite shift the first row loses M-t ones. Here
    # t=b off the diagonal and t=b+128 on it. Each pair starts balanced.
    assert min(X[-3], Y[-3]) >= PAIRS
    row_loss = H*((M-b)*total - 128*Y[-3])
    col_loss = H*((M-b)*total - 128*X[-3])
    assert min(row_loss, col_loss)*10 >= s
    dr = Q(2*PAIRS*row_loss**2, q)
    dc = Q(2*PAIRS*col_loss**2, q)
    assert min(dr, dc) > 4
    target = p*(1-Q(1, s))*Q(n-k, n-1)
    wr, wc = (target-R)/dr, (target-C)/dc
    assert 0 < wr < Q(1, 3) and 0 < wc < Q(1, 3)
    variants = [orbit_counts(s, k, r, c, F) for r, c in
                ((R, C), (R+dr, C), (R, C+dc))]
    means = [sum(w*a for w, a in zip((1-wr-wc, wr, wc), values))
             for values in zip(*variants)]
    return F, means, delta, R+C


def sizes(s):
    q = s*s
    densities = [Q(2, 3), Q(3, 4), Q(7, 10), Q(5, 7), Q(361, 512),
                 Q(723, 1024), Q(355, 512) + Q(5923, 4273*512)]
    densities += [(340+j+Q(101, 193))/M for j in (1, 11, 22, 32, 43)]
    # Approach exactly terminating expansions from below in the payoff
    # so the first few denominators are retained even on a dyadic grid.
    for anchors in ((64,), (128,), (512,), (64, 4096), (64, 4096, 2**30),
                    (512, 2**18, 2**40)):
        u = 1/(1+sum(Q(1, (4 << i)*a) for i, a in enumerate(anchors)))
        densities += [(b+u)/M - Q(1, q) for b in (341, 350, 383)]
    ks = [ceil(p*q) for p in densities]
    assert len(set(ks)) == len(ks) == 30
    assert min(ks) == ceil(Q(2*q, 3)) and max(ks) == 3*q//4
    return ks


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    hist = Counter()
    largest = Q()
    for power in (64, 96, 128, 256, 512):
        s, N = 1 << power, cutoff(power)
        q, n = s*s, s**4
        population = (n*(q-1), n*(s-1)*q, n*(s-1)*q, n*(s-1)**2*q)
        assert sum(population) == ff(n)
        for k in sizes(s):
            b = floor(Q(M*k, q) - Q(1, 2))
            game = triangular(Q(M*k, q)-b, N)
            low, high = (check_table(s, k, b, game, H) for H in (1, 2))
            target = Q(ff(k), q*(q+1))
            w = (target-low[0])/(high[0]-low[0])
            assert Q(1, 10) < w < Q(9, 10)
            for x, y, count in zip(low[1], high[1], population):
                assert ((1-w)*x+w*y)/count == Q(ff(k), ff(n))
            for _, _, delta, margin in (low, high):
                hist[len(game[3]), (delta > 0) - (delta < 0)] += 1
                largest = max(largest, margin)
    assert sum(hist.values()) == 300
    assert {length for length, _ in hist} == set(range(8))
    assert {sign for _, sign in hist} == {-1, 0, 1}
    print("Tables by retained terms and correction sign", dict(sorted(hist.items())))
    print("Largest corrected R+C before mixing, approximately", float(largest))
    print("All 150 mixtures passed on all four orbits.")


if __name__ == "__main__":
    main()
