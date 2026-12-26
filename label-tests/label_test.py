"""Exact integer and rational tests of the two label bounds. Python 3.10+."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from random import Random


def compositions(t, d):
    if d == 1:
        yield (t,)
    else:
        for i in range(t + 1):
            for tail in compositions(t - i, d - 1):
                yield (i,) + tail


def quotient():
    count = 0
    for d, t in product(range(1, 9), range(11)):
        r = t % d
        best = None
        for z in compositions(t, d):
            energy = d * sum(x*x for x in z) - t*t
            assert energy >= r*(d-r)
            best = energy if best is None else min(energy, best)
            count += 1
        assert best == r*(d-r)
    print('Integer quotient count vectors:', count)


def gram(dim, sets):
    points = list(product(range(3), repeat=dim))
    H = len(points)
    D, U, sizes, norm = [], [], [], []
    for S in sets:
        t = len(S)
        assert len(set(S)) == t and t >= 2
        sizes.append(t)
        norm.append(t*(t-1))
        D.append(Counter(tuple((a-b) % 3 for a, b in zip(x, y))
                         for x, y in permutations(S, 2)))
        def centered(chi):
            c = Counter(sum(a*b for a, b in zip(chi, x)) % 3 for x in S)
            return (3*sum(v*v for v in c.values()) - t*t)//2 - t
        U.append([centered(chi) for chi in points])
    lam = max(sum(row[g] for row in D) for g in points)
    for i, j in product(range(len(sets)), repeat=2):
        overlap = sum(D[i][g]*D[j][g] for g in points)
        assert sum(a*b for a,b in zip(U[i], U[j])) == H*overlap
        if i == j:
            assert overlap >= norm[i]
        if lam == 1:
            assert overlap == (norm[i] if i == j else 0)
    # Test (1) with a different threshold per column.
    for num in range(5):
        limits = [t*num//4 for t in sizes]
        common = sum(all(u+t <= b for u,t,b in zip(line,sizes,limits))
                     for line in zip(*U))
        penalty = sum(Fraction((t-b)**2,d)
                      for t,b,d in zip(sizes,limits,norm))
        assert common*penalty <= H*lam
    return lam


def check():
    rng = Random(734)
    cases = 0
    for dim in (2, 3, 4):
        pts = list(product(range(3), repeat=dim))
        # One pair for each pair of opposite nonzero differences.
        assert gram(dim, [(pts[0],x) for x in pts[1:] if next(v for v in x if v)==1]) == 1
        cases += 1
        for _ in range(32):
            sets = [rng.sample(pts, rng.randint(2,min(len(pts),14))) for _ in range(6)]
            gram(dim, sets)
            cases += 1
    print('Character and difference matrix comparisons:', cases)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    quotient()
    check()
