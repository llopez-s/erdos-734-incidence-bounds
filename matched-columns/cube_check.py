"""Exact finite certificate for the three-column cube inequality.

Run with Python 3.10+ and assertions enabled. No numerical solver is used.
The collapsed colors A, B, C are encoded as 0, 1, 2.
"""
from collections import Counter
from itertools import product, combinations

A, B, C = range(3)
TRIPLES = list(product(range(3), repeat=3))
EDGES = tuple(combinations(range(3), 2))


def score(x, y, d):
    i, j = EDGES[d]
    k = 3-i-j
    four = x[i], x[j], y[i], y[j]
    if four == (C,)*4:
        return 0
    count = Counter(four)
    if sorted(count.values()) != [1, 3]:
        return None
    (major, _), (minor, _) = count.most_common()
    u, v = (x[k], y[k]) if x[i] == x[j] else (y[k], x[k])
    if (major, minor) == (B, C):
        return (-2, 2, -1)[u] if v == A else 0
    if (major, minor) == (C, A):
        return int(u == C)
    if (major, minor) == (C, B):
        if u == A:
            return (-2, 2, 0)[v]
        return int(u == C and v != A)
    return 0


def cubes():
    # Order the 8 vertices by their binary indices. For each new vertex
    # intersect the lists allowed by its already labelled neighbors.
    points = set(TRIPLES)
    allowed = []
    for d in range(3):
        t = {}
        for x in TRIPLES:
            t[x] = {}
            for y in TRIPLES:
                w = score(x, y, d)
                assert w == score(y, x, d)
                if w is not None:
                    t[x][y] = w
        allowed.append(t)
    hist = Counter()
    stack = []

    def step(total):
        h = len(stack)
        if h == 8:
            assert total >= 0, (total, tuple(stack))
            hist[total] += 1
            return
        prev = [allowed[d][stack[h ^ (1 << d)]] for d in range(3) if h & (1 << d)]
        for t in points.intersection(*prev):
            stack.append(t)
            step(total + sum(a[t] for a in prev))
            stack.pop()

    step(0)
    return dict(sorted(hist.items()))


def model(r, poly):
    # Binary field labels L_i(x)=ix modulo the additive line {0,1}.
    # The cuts are chosen using a nonzero binary functional
    # that does not vanish at 1. In these coordinates take the low bit.
    def mul(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x & r:
                x ^= poly
            y >>= 1
        return z

    q = r//2
    R = range(r)
    T = [[mul(i, x) for x in R] for i in R]
    for i in R[1:]:
        assert sorted(T[i]) == list(R)
    for i, j in combinations(R, 2):
        h = T[i ^ j].index(1)
        for x in R:
            raw = [T[u][v] & 1 for u in (i, j) for v in (x, x ^ h)]
            assert sum(raw) in (1, 3)
    for x, y in combinations(R, 2):
        d = [(T[i][x] ^ T[i][y]) >> 1 for i in R
             if not ((T[i][x] ^ T[i][y]) & 1)]
        assert sorted(d) == list(range(q))
    blocks = [tuple(x*q+v for v in range(q)) for x in R]
    for i in R:
        for c in (0, 1):
            S = [x for x in R if T[i][x] & 1 == c]
            if len(S) < 2:
                continue
            for b in range(q):
                blocks.append(tuple(x*q+((T[i][x] >> 1) ^ b) for x in S))
    seen = Counter(e for block in blocks for e in combinations(block, 2))
    n = r*q
    assert len(seen) == n*(n-1)//2 and set(seen.values()) == {1}
    return len(seen), dict(sorted(Counter(map(len, blocks)).items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    counts = cubes()
    print('Weight histogram', counts, flush=True)
    assert sum(counts.values()) == 452585 and min(counts) == 0
    for r, poly in [(4,7), (8,11), (16,19), (32,37)]:
        print('rows', r, 'pairs and size histogram', model(r, poly))
