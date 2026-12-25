"""Integer checks for 'Quadratic evaluations and pair coverage'.

Python 3.10+ standard library. Run without -O. No asymptotic claim
depends on this program.
"""
from collections import Counter
from itertools import combinations, product


def even(q, poly):
    K = range(q)

    def mul(x, y):
        r = 0
        while y:
            if y & 1:
                r ^= x
            x <<= 1
            if x >= q:
                x ^= poly
            y >>= 1
        return r

    tab = [[mul(i, j) for j in K] for i in K]
    def m(x, y):
        return tab[x][y]
    def sq(x):
        return m(x, x)
    inv = [0] + [tab[i].index(1) for i in range(1, q)]
    def tr(x):
        y = 0
        for _ in range(q.bit_length() - 1):
            y = sq(y) ^ x
        assert y in (0, 1)
        return y

    def value(p, z):
        a, b, c = p
        return c if z == q else a ^ m(b, z) ^ m(c, sq(z))

    def difference(p, r):
        return tuple(x ^ y for x, y in zip(p, r))

    forms = list(product(K, repeat=3))
    zero = (0, 0, 0)
    roots = {p: tuple(z for z in range(q + 1) if value(p, z) == 0) for p in forms}
    for a, b, c in forms[1:]:
        assert len(roots[a, b, c]) == (
            1 if b == 0 else 2 * (1 - tr(m(m(a, c), sq(inv[b])))))

    def check(family):
        for p, r in combinations(family, 2):
            assert roots[difference(p, r)]

    # For every single outsider of a specified plane test the exact count.
    h = q * (q + 1) // 2
    for pos in (1, 2):
        plane = [p for p in forms if p[pos] == 0]
        check(plane)
        for out in forms:
            if out[pos]:
                assert sum(bool(roots[difference(p, out)]) for p in plane) == h

    # Representative lift, its two agreements, and the same-b agreements.
    for lam in range(1, q):
        def g(x):
            return x ^ m(lam, sq(x))
        def lift(u):
            b, x = u
            return g(x), b, m(lam, sq(b))
        v = inv[lam]
        assert {x for x in K if g(x) == 0} == {0, v}
        lifts = {lift(u): u for u in product(K, repeat=2)}
        assert set(lifts) == {p for p in forms
                              if p[2] == m(lam, sq(p[1])) and tr(m(lam, p[0])) == 0}
        assert len(lifts) == q*q//2
        for p, r in combinations(lifts, 2):
            b, x = lifts[p]
            d, y = lifts[r]
            if b == d:
                assert roots[difference(p, r)] == (q,)
            else:
                z = m(x ^ y, inv[b ^ d])
                w = m(x ^ y ^ v, inv[b ^ d])
                assert set(roots[difference(p, r)]) == {z, w}
                assert value(p, z) == g(x ^ m(b, z))
                assert value(p, w) == g(x ^ m(b, w))

    # Directions in a nonempty dense affine restriction and the variance.
    fam = [p for p in forms if p[1] == 1 and (3*p[0]+p[2]) % 5]
    n = len(fam)
    counts = [Counter(value(p, t) for p in fam) for t in range(q + 1)]
    assert sum((q*c[y]-n)**2 for c in counts for y in K) == q*n*(q*q-n)
    assert sum(s*(s-1) for c in counts for s in c.values()) == n*(n-1)
    assert forms[0] == zero
    print("even", q, "differences", q**3-1, "HM counts", 2*(q**3-q*q),
          "lift families", q-1, "restriction", n)


def repeated():
    q = 11
    fam = [(0, 0, 0), (1, 0, 0), (0, 0, 1), (1, 2, 1), (4, -8, 4)]
    pairs = list(combinations(range(5), 2))
    hits = Counter()
    for x, y in [(z, 1) for z in range(q)] + [(1, 0)]:
        values = [(a*x*x + b*x*y + c*y*y) % q for a, b, c in fam]
        assert max(Counter(values).values()) == 2
        for i, j in pairs:
            if values[i] == values[j]:
                hits[i, j] |= 1 << (x if y else q)
    assert all(hits[p] for p in pairs)
    assert hits[0, 3] == 1 << 10 and hits[0, 4] == 1 << 1
    assert hits[1, 2] == (1 << 1) + (1 << 10)
    assert not any(all((T & hits[p]).bit_count() == 1 for p in pairs)
                   for T in range(1 << (q+1)))
    print("repeated fibres F11: 10 distinct pairs, 0 of 4096 index choices exact")


def odd(q):
    K = range(q)
    def norm(v):
        z = next(x for x in v if x % q)
        return tuple(x * pow(z, -1, q) % q for x in v)
    def dot(v, w):
        return sum(x*y for x, y in zip(v, w)) % q

    points = [(1, z) for z in K] + [(0, 1)]
    def evalrow(t):
        x, y = t
        return x*x % q, x*y % q, y*y % q
    def prod(s, t):
        x, y = s
        u, v = t
        return norm((y*v, -x*v-y*u, x*u))

    directions = sorted({norm(p) for p in product(K, repeat=3) if any(p)})
    assert len(directions) == q*q+q+1
    roots = {d: [t for t in points if not dot(d, evalrow(t))] for d in directions}
    # Integer test function of zero mean with distinct coordinate values.
    u = {t: 2*i-q for i, t in enumerate(points)}
    assert sum(u.values()) == 0
    weights = Counter()
    for s, t in product(points, repeat=2):
        weights[prod(s, t)] += u[s]*u[t]
    assert sum(weights.values()) == 0
    rankone = 0
    for xi in directions:
        # Count each projective direction once. The transform is q times this.
        total = sum(weights[d] for d in directions if not dot(xi, d))
        a, b, c = xi
        if (a*c-b*b) % q == 0:
            t, = [t for t in points if norm(evalrow(t)) == xi]
            assert total == -u[t]**2
            rankone += 1
        else:
            def g(t):
                x, y = t
                return norm((b*x-a*y, c*x-b*y))
            assert all(g(g(t)) == t and dot(xi, prod(t, g(t))) == 0 for t in points)
            assert total == sum(u[t]*u[g(t)] for t in points)
            assert sum(bool(roots[d]) for d in directions
                       if not dot(xi, d)) <= (q+3)//2
    assert rankone == q+1

    # Nontrivial intersecting example consisting of squares of linear forms.
    fam = {(x*x % q, 2*x*y % q, y*y % q) for x, y in product(K, repeat=2)}
    n = len(fam)
    assert n == (q*q+1)//2
    assert max(max(Counter(dot(d, r) for r in fam).values()) for d in directions) <= q
    direct = 0
    tangent = 0
    for p, r in combinations(fam, 2):
        d = norm(tuple(x-y for x, y in zip(p, r)))
        assert roots[d]
        direct += 2*weights[d]
        tangent += 2*(len(roots[d]) == 1)
    assert tangent*q**3 <= (q*q-1)*n*n + (q+1)*n*q**3
    # Plancherel by integer counts of collisions. Avoid complex roots of unity.
    dual = {}
    fourier = 0
    for xi in directions:
        collisions = sum(s*s for s in Counter(dot(xi, r) for r in fam).values())
        dual[xi] = q*collisions - n*n
        assert 0 <= dual[xi] <= q*q*n
        fourier += dual[xi]*q*sum(weights[d] for d in directions if not dot(xi, d))
    assert sum(dual.values()) == q**3*n-n*n
    assert fourier == q**3*direct
    for d in directions:
        i = next(i for i, z in enumerate(d) if z)
        cells = Counter(tuple((p[j]-p[i]*d[j]) % q for j in range(3)) for p in fam)
        mass = sum(v for xi, v in dual.items() if not dot(xi, d))
        assert mass == q*q*sum(v*v for v in cells.values()) - n*n
    print("odd", q, "directions", len(directions), "squares", n,
          "ordered tangencies", tangent, "weighted sum", direct)


if __name__ == "__main__":
    assert __debug__
    repeated()
    for q, poly in [(2, 0b11), (4, 0b111), (8, 0b1011), (16, 0b10011)]:
        even(q, poly)
    for q in (3, 5, 7, 11, 13, 17):
        odd(q)
