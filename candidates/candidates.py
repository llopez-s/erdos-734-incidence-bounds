"""Exact finite checks for Transversal blocks and candidate columns.

Run with Python 3.10+ and assertions enabled. No third-party packages.
The finite computations are not used in the asymptotic proof.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product


def odd_field(q, split):
    """Prime q. Split one slope into an individual column for each row pair."""
    X = range(q)
    S = []
    for i in X:
        perm = [[(i*x+b) % q for b in X] for x in X]
        masks = combinations(X, 2) if i == q-1 and split else [tuple(X)]
        S.extend((tuple(d), perm) for d in masks)
    return X, S, list(permutations(X))


def four():
    """A nonregular action in one column of a split F4 construction."""
    X = range(4)
    T = [tuple(x ^ h for x in X) for h in X]
    S = []
    z = [0, 2, 3, 1]  # Multiplication by a root of X^2+X+1.
    for slope in [list(X), z, [z[x] ^ x for x in X]]:
        S.append((tuple(X), [[b ^ slope[x] for b in X] for x in X]))
    for d in combinations(X, 2):
        if d == (0, 1):
            # Elements 0,1 act trivially; 2,3 both swap labels 0 and 1.
            perm = [tuple(X), tuple(X), (1, 0, 2, 3), (1, 0, 2, 3)]
        else:
            perm = [tuple(X)] * 4
        S.append((d, perm))
    return X, S, T


def check(X, S, G):
    q = len(X)
    assert all(len(set(p)) == q for d, w in S for p in w)
    assert all(set(t) == set(X) for t in G)
    assert {t[0] for t in G} == set(X)
    assert all(tuple(t[u[x]] for x in X) in G for t in G for u in G)
    blocks = [tuple((x, b) for b in X) for x in X]
    for d, w in S:
        for b in X:
            blocks.append(tuple(sorted((x, w[x][b]) for x in d)))
    pairs = Counter(pair for B in blocks for pair in combinations(B, 2))
    assert pairs == Counter(combinations(product(X, X), 2))
    M = max(Counter(map(len, blocks)).values())

    def law(x, y):
        return Counter(tuple(i for i, (d, w) in enumerate(S)
                             if w[y][w[x].index(a)] == b)
                       for a, b in product(X, repeat=2))

    A = {(x, y): law(x, y) for x, y in product(X, repeat=2)}
    for (x, y), dist in A.items():
        assert all(A[t[x], t[y]] == dist for t in G)
        for i in range(len(S)):
            assert sum(v for F, v in dist.items() if i in F) == q
        if x != y:
            for F in dist:
                assert all(sum(t[x] in S[i][0] and t[y] in S[i][0]
                               for i in F) == 1 for t in G)

    # Joint candidate probabilities and the mixture of differences.
    origin = tuple(X)
    inv = {d: tuple(d.index(v) for v in X) for d in G}
    assert origin in inv
    nontrivial = 0
    for i, j in combinations(range(len(S)), 2):
        _, u = S[i]
        _, v = S[j]
        kernel = Counter()
        for h in G:
            kernel[h] = sum(n for F, n in A[0, h[0]].items() if i in F and j in F)
        mix = Counter()
        for a in X:
            sets = defaultdict(list)
            for d in G:
                x = d[0]
                sets[v[x].index(u[x][a])].append(d)
            for B in sets.values():
                for d, e in product(B, repeat=2):
                    h = tuple(inv[d][e[z]] for z in X)
                    mix[h] += 1
        assert all(mix[h] == len(G)*kernel[h] for h in G)
        if q == 4 and i == 3 and j > i:
            assert [kernel[h] for h in G] == [4, 4, 2, 2]
        nontrivial += any(0 < kernel[h] < q for h in G)
        common = len(set(S[i][0]).intersection(S[j][0]))
        assert common*sum(kernel.values()) <= q*len(G)
    print(f"q={q} group={len(G)} columns={len(S)} M={M} "
          f"pairs={len(pairs)} intermediate kernels={nontrivial}")
    return M, nontrivial


def cuts():
    # Exhaust all f and nonempty B on the noncommutative group S3.
    G = list(permutations(range(3)))
    n = len(G)
    gd = [[G.index(tuple(g[d[t]] for t in range(3))) for d in G] for g in G]
    count = tie = 0
    for values in product([0, 1], repeat=n):
        for mask in range(1, 1 << n):
            B = [i for i in range(n) if (mask >> i) & 1]
            for g in range(n):
                vals = [values[gd[g][d]] for d in B]
                u = Fraction(sum(vals), len(vals))
                excess = sum(max(Fraction(0), abs(x-u)-Fraction(1, 2)) for x in vals)/len(vals)
                assert excess == min(u, 1-u)*abs(u-Fraction(1, 2))
                tie += u == Fraction(1, 2)
                count += 1
    print("S3 cut identities", count, "ties", tie)
    assert count == 64*63*6


def profiles():
    for q in range(2, 1001):
        m = 3*(q-2)+2
        total = 3*sum(s*(s-1) for s in range(2, q))+2*q*(q-1)
        assert total == q*q*(q-1)
        assert 3*sum(s*(s-1) for s in range(2, q+1))-total == q*(q-1)
        size = 3*sum(range(2, q))+2*q
        assert 2*size - q*m == 5*q-6
    print("profiles", 999)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run these checks without -O or -OO.")
    assert check(*odd_field(3, True)) == (9, 0)
    assert check(*odd_field(5, False)) == (30, 0)
    assert check(*four()) == (24, 7)
    cuts()
    profiles()
