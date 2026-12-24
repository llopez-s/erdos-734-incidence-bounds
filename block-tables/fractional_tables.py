"""Exact finite checks for Sharp ranks for fractional pair covers.

Python 3.10+ standard library. The triangular game is evaluated in sparse
form. The final rounding and orbit calculations below are independent tests
on small circulants, not asymptotic thresholds for the large constructions.
"""
from fractions import Fraction as Q
from math import ceil, isqrt
from collections import Counter


def triangular(u, N):
    assert Q(1, 2) <= u <= Q(3, 2)
    tau = 1 / u
    h = int(128 * (tau - Q(1, 2)))
    e = tau - Q(1, 2) - Q(h, 128)
    K, a = [], []
    while e > 0:
        y = Q(1, 4 << len(K))
        d = ceil(y / e)
        if d > N:
            break
        assert d >= 32 and (not K or 2 * d >= K[-1] * (K[-1] - 1))
        a.append(y)
        K.append(d)
        e -= y / d
    assert 0 <= e <= Q(1, N)
    l = len(K)
    base = a + [Q(1, 2 << l)]
    t = sum((Q(1, d) for d in K), Q())
    Z = Q(1, 2) - t + sum(z / d for z, d in zip(a, K))
    assert t <= Q(1, 16) and Z >= t
    g = [[int(r == j) - int(r > j) for r in range(l+1)] for j in range(l)]
    coeff = [Q() for _ in K]
    for i, d in enumerate(K):
        coeff[i] += Q(1, 2*d)
        for j in range(i):
            coeff[j] -= Q(1, (2 << (i-j))*d)
    # Omit columns with zero mass. A sparse dictionary also keeps the
    # h isolated entries of 128 and all the bottom diagonal entries.
    x = base + [z / d for z, d in zip(a, K)] + [Q(1, 128)]*h
    y = [Z - sum(map(abs, coeff))] + list(map(abs, coeff))
    y += [Q(1, d) for d in K] + [Q(1, 128)]*h
    A = {}
    for r in range(l+1):
        A[r, 0] = 2
        for j in range(l):
            A[r, 1+j] = 2 + (1 if coeff[j] >= 0 else -1)*g[j][r]
            A[r, 1+l+j] = 2 - int(r == j)
    for i, d in enumerate(K + [128]*h):
        A[1+l+i, 1+l+i] = d
    mass = tau - e
    assert min(x+y) >= 0 and sum(x) == sum(y) == mass
    row, col = [Q() for _ in x], [Q() for _ in y]
    for (i, j), d in A.items():
        row[i] += d*y[j]
        col[j] += d*x[i]
    assert set(row + col) == {1}
    mu = sum(d*d*x[i]*y[j] for (i, j), d in A.items()) / mass**2
    assert mu < 67
    return A, [z / mass for z in x], [z / mass for z in y], K


def check_game():
    tests = [Q(1, 2), Q(3, 2), Q(1), Q(5923, 4273), Q(8, 13)]
    tests += [Q(j, 97) for j in range(49, 146)]
    hist = Counter()
    for N in [100, 10**4, 10**11, 10**65, 10**257]:
        for u in tests:
            A, x, y, K = triangular(u, N)
            hist[len(K)] += 1
            if N != 10**65:
                continue
            # The circulants have two consecutive values. Even very large
            # entries need only the common row count of each value.
            M, b = 512, 360
            mean, F = Q(), Q()
            for (i, j), d in A.items():
                lo, rem = divmod(b+d, M)
                assert b+d == (M-rem)*lo + rem*(lo+1)
                mean += x[i]*y[j]*d/M
                F += x[i]*y[j]*Q((M-rem)*lo*(lo-1)+rem*lo*(lo+1), M)
            mean += Q(b, M)  # includes the zero positions in the sparse game
            assert b + 128 < M and F <= Q(162, M*M) < Q(1, 8)
            assert abs(mean - (b+u)/M) <= Q(4, M*N)
            assert 2*F + mean >= Q(2, 3)
    print("Triangular games by number of retained terms", dict(sorted(hist.items())))
    assert max(hist) >= 6 and 0 in hist


def prototype(s, a, b, delta, high):
    types = b * (2 if high else 1)
    step = s // types
    kind = [(i*types)//s for i in range(s)]
    assert set(Counter(kind).values()) <= {step, step+1}
    D = [[(2 if high else 1) * int(
        (not high or kind[i] % 2 == kind[j] % 2) and
        (i*b//s - j*b//s) % b < a)
          for j in range(s)] for i in range(s)]
    total = sum(map(sum, D))
    assert abs(total - Q(a*s*s, b)) <= 2*types**2
    if not s % types:
        assert {sum(r) for r in D} == {sum(c) for c in zip(*D)} == {s*a//b}
    k = a*s*s//b + delta
    delta = k-total
    assert 2*s*s <= 3*k and 4*k <= 3*s*s
    if delta:
        side = isqrt(abs(delta)-1)+1
        assert side <= step
        start = next(j for j in range(s) if (not j or kind[j-1] != kind[j])
                     and (D[0][j] == 0) == (delta > 0))
        for t in range(abs(delta)):
            D[t//side][start + t % side] += 1 if delta > 0 else -1
    assert sum(map(sum, D)) == k
    assert 0 <= min(map(min, D)) <= max(map(max, D)) <= 1 + high
    return D


def counts(D):
    # Ordered pair totals in the four disjoint orbits.
    def ff(t):
        return t*(t-1)
    k = sum(map(sum, D))
    same = sum(ff(d) for row in D for d in row)
    row = sum(ff(sum(r)) for r in D) - same
    col = sum(ff(sum(c)) for c in zip(*D)) - same
    return (same, row, col, ff(k)-same-row-col)


def spread(D):
    out = [list(r) for r in D]
    s = len(D)
    left = list(range(s))
    # For these small prototypes choose a strongest partner and stop at
    # the target increase instead of requesting 1000 disjoint pairs.
    initial = sum(sum(r)**2 for r in D)
    while sum(sum(r)**2 for r in out) - initial < 4*s*s:
        i = left.pop(0)
        j = max(left, key=lambda a: sum(abs(d-e) for d,e in zip(D[i], D[a])))
        left.remove(j)
        out[i] = list(map(min, D[i], D[j]))
        out[j] = list(map(max, D[i], D[j]))
    return out


def mixture(s, a, b, delta):
    q = s*s
    n = q*q
    k = q*a//b + delta
    prob = Q(k*(k-1), n*(n-1))
    populations = counts([[q]*s for _ in range(s)])
    assert sum(populations) == n*(n-1)
    targets = [prob*z for z in populations]
    variants = []
    for high in [False, True]:
        D = prototype(s, a, b, delta, high)
        E = spread(D)
        G = list(zip(*spread(list(zip(*D)))))
        base, rows, cols = map(counts, (D, E, G))
        assert base[0] == rows[0] == cols[0]
        assert rows[2] == base[2] and cols[1] == base[1]
        # Same-row and same-column targets include pairs in a common cell.
        w = (targets[0]+targets[1]-base[0]-base[1])/(rows[1]-base[1])
        z = (targets[0]+targets[2]-base[0]-base[2])/(cols[2]-base[2])
        assert 0 < w < Q(1, 3) and 0 < z < Q(1, 3)
        variants.append([(1-w-z, base), (w, rows), (z, cols)])
    low, high = [v[0][1][0] for v in variants]
    t = (targets[0] - low)/(high-low)
    assert 0 < t < 1
    for j in range(4):
        total = sum(v*p*cnt[j] for v,group in zip((1-t, t), variants)
                    for p,cnt in group)
        assert total/populations[j] == prob
    return 1-t


def large_size(s):
    q = s*s
    n = q*q
    assert (n-1)*(n-2) + 2*q*(q-1) + 2*(q-1) == n*(n-1)
    H = [[2*((i+j)%2) for j in range(s)] for i in range(s)]
    rows = [[0]*s, [2]*s] + H[2:]
    options = ([[1]*s for _ in range(s)], H, rows, list(zip(*rows)))
    f, r = Q(q-1, q+1), Q(q-s, q+1)
    weights = (1-f, f-r, r/2, r/2)
    assert min(weights) >= 0 and sum(weights) == 1
    population = counts([[q]*s for _ in range(s)])
    for c, tot in zip(zip(*map(counts, options)), population):
        assert sum(w*v for w,v in zip(weights, c))/tot == Q(q*(q-1), n*(n-1))


if __name__ == "__main__":
    check_game()
    weights = []
    for s, a, b in [(144, 2, 3), (144, 3, 4), (180, 7, 10), (168, 5, 7),
                    (149, 2, 3), (153, 3, 4), (181, 7, 10), (169, 5, 7)]:
        for delta in [-32, -6, 0, 7, 30]:
            k = a*s*s//b + delta
            if 2*s*s <= 3*k and 4*k <= 3*s*s:
                weights.append(mixture(s, a, b, delta))
    print("Mixtures checked on all four orbits", len(weights))
    print("Smallest mass on the lower law", min(weights))
    for s in range(2, 102, 2):
        large_size(s)
    print("Large-size examples", 50)
    print("All checks passed.")
