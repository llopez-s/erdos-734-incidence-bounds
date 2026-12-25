"""Exact finite checks for Block sizes in two systems of translates.

Run with Python 3.10+ and assertions enabled. No third-party packages.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random


def difference_set(k):
    """First small cyclic perfect difference set containing 0 and 1."""
    v = k*(k-1)+1
    for extra in combinations(range(2, v), k-2):
        s = (0, 1, *extra)
        if len({(a-b) % v for a, b in permutations(s, 2)}) == v-1:
            return s
    raise AssertionError(k)


def check(name, group, plus, minus, S, restricted, seed):
    rand = Random(seed)
    P = sorted(x for x in group if not restricted or rand.randrange(5))
    n, v, q = len(P), len(group), len(S)
    zero = minus(group[0], group[0])
    diff = Counter(minus(a, b) for a, b in permutations(S, 2))
    delta = sum(abs(diff[d]-1) for d in group if d != zero)
    assert n > q
    def label(side, x, i):
        return minus(x, i) if not side else minus(i, x)

    lines = {(a, i): [x for x in P if label(a, x, i) in S]
             for a, i in product(range(2), group)}
    for (a, i), L in lines.items():
        assert len(set(label(a, x, i) for x in L)) == len(L)
    for x, a in product(P, range(2)):
        flags = [label(a, x, i) for i in group if x in lines[a, i]]
        assert set(flags) == set(S) and len(flags) == q
    overlap = 0
    for x, y in permutations(P, 2):
        left = {label(0, y, i) for i in group if x in lines[0, i] and y in lines[0, i]}
        right = {label(1, x, i) for i in group if x in lines[1, i] and y in lines[1, i]}
        assert left == right and len(left) == diff[minus(x, y)]
        assert all(minus(plus(x, y), minus(y, s)) == plus(x, s) for s in left)
        overlap += max(0, len(left)-1)
    assert overlap <= v*delta
    for a in range(2):
        ks = [len(lines[a, i]) for i in group]
        assert sum(ks) == n*q
        assert sum(k*(k-1) for k in ks) <= n*(n-1)+v*delta
        assert sum((v*k-n*q)**2 for k in ks) == v*v*sum(k*k for k in ks)-v*n*n*q*q

    # Partition each uncovered graph on a support into cliques, so
    # a support can contribute overlapping fragments of different sizes.
    todo = set(combinations(P, 2))
    def edge(x, y):
        return (min(x, y), max(x, y))

    blocks = []
    order = list(lines)
    rand.shuffle(order)
    for a, i in order:
        L = lines[a, i]
        for x, y in combinations(L, 2):
            if (x, y) not in todo:
                continue
            B = [x, y]
            for z in L:
                if z not in B and all(edge(w, z) in todo for w in B):
                    B.append(z)
            for x1, y1 in combinations(B, 2):
                todo.remove(edge(x1, y1))
            # Deliberately omit some pairs and some individual incidences.
            mode = rand.randrange(5)
            piece = B[:] if mode > 1 else B[:-1] if mode == 1 else []
            if len(piece) < 2:
                piece = []
            blocks.append((a, i, B, piece))
    blocks.extend((None, None, [x, y], []) for x, y in sorted(todo))
    cnt = Counter(edge(x, y) for _, _, B, _ in blocks for x, y in combinations(B, 2))
    assert cnt == Counter(combinations(P, 2))
    assert all(2 <= len(B) < n for _, _, B, _ in blocks)
    assert all(set(piece) <= set(B) for _, _, B, piece in blocks)
    assert all(not piece or set(piece) <= set(lines[a, i]) for a, i, B, piece in blocks)
    deg = Counter(x for _, _, B, _ in blocks for x in B)
    assert min(deg.values()) >= 2
    loss = sum(len(B)*(len(B)-1)-len(D)*(len(D)-1) for _, _, B, D in blocks)
    kept = sum(len(D) for _, _, _, D in blocks)
    assert 0 < loss < n*(n-1)
    var = []
    for side in range(2):
        AT, U, dist, total = Counter(), Counter(), Counter(), Counter()
        for i in group:
            L = lines[1-side, i]
            for x in L:
                total[x, label(1-side, x, i)] = len(L)-1
        norm = 0
        for a, i, B, D in blocks:
            if not D:
                continue
            if a == side:
                norm += len(D)
                for x, y in product(B, D):
                    s = label(a, y, i)
                    AT[x, s] += 1
                    if x in D and x != y:
                        U[x, s] += 1
            else:
                for x in D:
                    dist[x, label(a, x, i)] += len(D)-1
        assert set(AT) <= set(total) and len(total) == n*q
        assert all(total[h] >= U[h]+dist[h] and AT[h] >= U[h] for h in total)
        assert sum(AT.values()) - sum(U.values()) <= loss+kept
        assert sum(total.values()) - sum(U.values()) - sum(dist.values()) <= loss+overlap
        w = {x: Q(1, deg[x]-1) for x in P}
        alpha = {s: sum(w[x]*AT[x, s] for x in P)/sum(w.values()) for s in S}
        err = sum(w[x]*(AT[x, s]-alpha[s])**2 for x, s in total)
        assert err <= norm
        var.append(norm)
        assert sum(abs(AT[x, s]-alpha[s]) for x, s in total)**2 <= q*sum(deg.values())*norm
        kappa = Q(n*q, v)
        e = sum(abs(dist[x, s]-(kappa-1-alpha[s])) for x, s in total)
        e0 = sum(abs(total[h]+1-kappa) for h in total)
        rhs = e0+2*loss+kept+overlap
        assert max(0, e-rhs)**2 <= q*sum(deg.values())*norm
    assert sum(var) == kept
    print(name, "v n", v, n, "delta", delta, "blocks", len(blocks),
          "incidences retained", var, "ordered pairs dropped", loss, "overlap", overlap)


if __name__ == "__main__":
    assert __debug__
    for k in (3, 4, 5, 6):
        v = k*(k-1)+1
        S = difference_set(k)
        add = lambda x, y: (x+y) % v
        sub = lambda x, y: (x-y) % v
        for restrict in (False, True):
            check("cyclic", list(range(v)), add, sub, S, restrict, k+30)
        t = next(x for x in range(v) if x not in S)
        check("perturbed", list(range(v)), add, sub, S[:-1]+(t,), True, k+43)

    for p in (3, 5, 7, 11):
        group = list(product(range(p), repeat=2))
        add = lambda x, y: ((x[0]+y[0]) % p, (x[1]+y[1]) % p)
        sub = lambda x, y: ((x[0]-y[0]) % p, (x[1]-y[1]) % p)
        S = {(x, x*x % p) for x in range(p)}
        for restrict in (False, True):
            check("quadratic", group, add, sub, S, restrict, p+31)
