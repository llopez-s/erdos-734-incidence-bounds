"""Cross-checks for Sections 3 and 5 of midpoints.tex, Python 3.10+.

This builds one design far outside the desired size bound. The ordered
coset checks also use arbitrary representatives including repeated offsets.
"""
from collections import Counter
from itertools import combinations, product

p = 5
F = range(p)
G = list(product(F, repeat=4))
one = (0, 0, 0, 0)
i2, i6, i12 = (pow(a, -1, p) for a in (2, 6, 12))


def mul(x, y):
    a, b, c, e = x
    h, k, v, w = y
    return ((a+h) % p, (b+k) % p, (c+v+a*k) % p,
            (e+w+a*v+a*a*k*i2) % p)


def coordinates(g):
    a, b, c, e = g
    return a, b, (c-a*b*i2) % p, (e-a*c*i2+a*a*b*i12) % p


def check_curves():
    reps = [g for g in G if not g[0]]
    inverses = {r: tuple(-x % p for x in r) for r in reps}
    count = 0
    for s, z in product(F, repeat=2):
        gen = (1, s, s*i2 % p, (z+s*i6) % p)
        elem = one
        for h in F:
            assert coordinates(elem) == (h, h*s % p, 0, h*z % p)
            for r in reps:
                _, x, u, v = r
                left = mul(inverses[r], elem)
                for rp in reps:
                    _, y, U, V = rp
                    actual = coordinates(mul(left, rp))
                    predicted = (h, (h*s+y-x) % p, (U-u+h*(x+y)*i2) % p,
                                 (V-v+h*(z+(u+U)*i2)+h*h*(y-x)*i12) % p)
                    assert actual == predicted
                    count += 1
            elem = mul(elem, gen)
        assert elem == one
    assert count == p**9
    print('Group products for ordered coset representatives:', count)


def check_example():
    A = frozenset(g for g in G if g[:2] == (0, 0))
    subgroups = {A}
    for g in G:
        if g in A:
            continue
        a = one
        H = set()
        for _ in F:
            H.add(a)
            a = mul(a, g)
        assert a == one and len(H) == p
        subgroups.add(frozenset(H))
    blocks = set()
    for H in subgroups:
        for x in G:
            blocks.add(tuple(sorted(mul(x, y) for y in H)))
    pairs = Counter(pair for B in blocks for pair in combinations(B, 2))
    assert len(pairs) == len(G)*(len(G)-1)//2
    assert set(pairs.values()) == {1}
    sizes = Counter(map(len, blocks))
    assert sizes == {5: 18750, 25: 25}
    print('Class-three example, blocks by size:', dict(sorted(sizes.items())))
    print('Unordered pairs, every multiplicity equal to one:', len(pairs))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    check_curves()
    check_example()
