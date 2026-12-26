"""Exact finite checks for Quadratic evaluation blocks in odd characteristic.

The projection test uses joins and meets of homogeneous triples, independently
of the fractional linear parametrization in the paper. All test arithmetic is
integral or in the indicated finite field. Run with assertions enabled.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from odd_field import Field


def cross(F, u, v):
    return tuple(F.sub[F.m[u[i]][v[j]]][F.m[u[j]][v[i]]]
                 for i, j in ((1, 2), (2, 0), (0, 1)))


def matmul(F, L, R):
    return tuple(F.dot(row, col) for row in (L[:2], L[2:])
                 for col in (R[::2], R[1::2]))


def adj(F, M):
    x, y, z, w = M
    return w, F.neg[y], F.neg[z], x


def determinant(F, M):
    return F.det(M[:2], M[2:])


def surface(F, M):
    x, y, z, w = M
    a, m, d = F.a, F.m, F.sub
    return a[a[d[w][x]][m[d[z][1]][y]]][m[z][d[z][7 % F.p]]]


def projection(F):
    p, q, d, m, a, inv = F.p, F.q, F.sub, F.m, F.a, F.inv
    # After negation, the initial and final lines are x=1 and y=1.
    start, end = (1, 0, F.neg[1]), (0, 1, F.neg[1])
    points = [(1, t, 1) for t in F.K]+[(0, 1, 0)]
    samples = infinity = 0
    support = set()
    for r, s in product(F.K[1:], repeat=2):
        t = a[r][s]
        h = F.sq[d[1][t]]
        G = (F.neg[a[d[3 % p][t]][m[h][inv[r]]]],
             d[d[7 % p][t]][m[h][inv[m[r][s]]]],
             a[1][t], a[d[3 % p][t]][m[h][inv[s]]])
        assert determinant(F, G) == (-16) % p and surface(F, G) == 0
        if t != 1:
            assert G not in support
            support.add(G)
        C = r, s, F.neg[1]

        def centre(A):
            x, y, z = cross(F, A, C)
            return F.neg[x], F.neg[y], z

        X, X1 = centre(start), centre(end)
        for P in points:
            on_C = cross(F, cross(F, P, X), C)
            T = cross(F, cross(F, on_C, X1), end)
            assert T[1] == T[2]
            v = P[1:]
            actual = F.normal((T[0], T[2]))
            expected = F.normal((F.dot(G[:2], v), F.dot(G[2:], v)))
            assert actual == expected
            samples += 1
            infinity += int(not T[2])
    assert len(support) == (q-1)**2-(q-2)
    quotients = Counter()
    scale = inv[(-16) % p]
    for G in support:
        Ginv = F.scale(scale, adj(F, G))
        for H in support:
            L = matmul(F, H, Ginv)
            assert determinant(F, L) == 1
            quotients[L] += 1
    assert sum(quotients.values()) == len(support)**2
    for (l, b, n, z), count in quotients.items():
        if not (l == z == 1 and n == 0):
            assert count <= 6*q
    assert sum(x*x for x in quotients.values()) <= 7*q**5
    return samples, infinity, len(quotients)


def normal_line(F, x, y):
    """ax+by=1 on the line xy. Return None if the line contains zero."""
    v = F.det(x, y)
    if not v:
        return None
    return F.scale(F.inv[v], (F.sub[y[1]][x[1]], F.sub[x[0]][y[0]]))


def opposite(F, x):
    return F.scale(F.neg[1], x)


def flag_data(F, Y):
    through = defaultdict(list)
    by_direction = defaultdict(list)
    for x in Y:
        for v in F.args:
            # Line through x with normal v.
            z = F.dot(x, v)
            by_direction[v, z].append(x)
            through[x].append(F.scale(F.inv[z], v) if z else None)
    return through, by_direction


def signed_flags(F):
    q = F.q
    rng = Random(734+q)
    Z = {(0, 0)} | {x for x in F.U if x < opposite(F, x)}
    Y = {x for x in Z if rng.randrange(5)} | {(0, 0)}
    through, bydir = flag_data(F, Y)
    m = len(Y)
    # Include the line at infinity in the incidence computation (size 0).
    assert sum(len(v)**2 for v in bydir.values()) == m*(q+m)
    assert sum(map(len, bydir.values())) == (q+1)*m
    sigma = {A: rng.choice([-1, 1]) for A in F.U if any(A)}
    sigma[None] = 0
    expected = Counter()
    for x, y in product(Y, repeat=2):
        if F.det(x, y):
            A, L = normal_line(F, x, y), normal_line(F, x, opposite(F, y))
            expected[x, A, L] += 1
            assert A and L and A != L
    assert all(c == 1 for c in expected.values())
    got = Counter()
    for x in Y:
        for A, L in product(through[x], repeat=2):
            if A and L and A != L:
                # The intersection L cap (-A) satisfies L.y=1, A.y=-1.
                y = normal_line(F, L, opposite(F, A))
                if y is not None and opposite(F, y) in Y:
                    got[x, A, L] += 1
    assert got == expected
    assert sum(sigma[A]*sigma[L] for x in Y for A, L in product(through[x], repeat=2)) == sum(
        sum(sigma[A] for A in through[x])**2 for x in Y)
    return len(got)


def fragments(F):
    q = F.q
    rng = Random(10734+q)
    Y = {x for x in F.U if any(x)}
    reps = {x: min(x, opposite(F, x)) for x in Y}
    S = sorted(set(reps.values()))
    lines = {A:[x for x in sorted(Y) if F.dot(A, x) == 1] for A in sorted(Y)}
    _, flags = flag_data(F, sorted(Y))
    pieces = defaultdict(list)
    covered = set()

    def retain(A, U):
        assert U <= set(lines[A])
        pairs = set(combinations(sorted(reps[x] for x in U), 2))
        if not pairs.isdisjoint(covered):
            return False
        covered.update(pairs)
        pieces[A].append(U)
        pieces[opposite(F, A)].append({opposite(F, x) for x in U})
        return True

    # Start with a partial packing on a selection of supports.
    for A in S:
        for _ in range(2):
            size = rng.randint(2, min(q, 5))
            retain(A, set(rng.sample(lines[A], size)))
    # Fill some remaining pairs. Leave the pairs of dependent forms out.
    for x, y in combinations(S, 2):
        if (x, y) in covered or not F.det(x, y) or rng.randrange(7) == 0:
            continue
        v = rng.choice([y, opposite(F, y)])
        assert retain(normal_line(F, x, v), {x, v})

    at = defaultdict(list)
    for A, sets in pieces.items():
        for U in sets:
            for x in U:
                at[x].append((A, U))
        assert all(len(U & V) <= 1 for U, V in combinations(sets, 2))
    nflags = multiple = negs = hits = 0
    for (v, z), points in flags.items():
        L = F.scale(F.inv[z], v) if z else None
        for x in points:
            nflags += 1
            same = [len(U) for A, U in at[x] if A == L]
            multiple += int(len(same) >= 2)
            others = 0
            for A, U in at[x]:
                y = normal_line(F, L, opposite(F, A)) if L else opposite(F, x)
                if y is not None and opposite(F, y) in U:
                    others += 1
            negs += others if L is None else 0
            predicted = sum(same)-len(same)+others-(len(at[x]) if L is None else 0)
            actual = sum(tuple(sorted((reps[x], reps[y]))) in covered for y in points
                         if reps[x] != reps[y])
            assert predicted == actual
            hits += actual
    assert hits == 8*len(covered)
    assert nflags == len(Y)*(q+1) and negs == sum(map(len, at.values()))
    assert sum(len(U)*(len(U)-1) for sets in pieces.values() for U in sets) == 4*len(covered)

    # The proof only needs pairwise-independent signs. Use distinct Walsh
    # characters within each support and average them exactly.
    checked = 0
    for A, sets in pieces.items():
        size = 1 << len(sets).bit_length()
        signs = [[(-1)**((j & (i+1)).bit_count()) for i in range(len(sets))]
                 for j in range(size)]
        for y in lines[A]+[None]:  # use -y on -A and None for infinity
            centred = [(q+1)*int(y in U)-len(U) for U in sets]
            values = [sum(x*t for x, t in zip(row, centred)) for row in signs]
            assert sum(t*t for t in values) == size*sum(t*t for t in centred)
            for x in lines[A]:
                idx = [i for i, U in enumerate(sets) if x in U]
                if len(idx) == 1:
                    i = idx[0]
                    assert sum(row[i]*t for row, t in zip(signs, values)) == size*centred[i]
                    checked += 1
    return nflags, multiple, negs, checked


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    for q in (3, 5, 7, 9, 11, 13, 17):
        F = Field(q)
        n, inf, support = projection(F)
        hits = signed_flags(F)
        flags, multi, opposite_count, checks = fragments(F)
        print(f'q={q}: projections={n} infinity={inf} quotients={support} '
              f'independent_pairs={hits} flags={flags} multiple={multi} '
              f'opposites={opposite_count} sign_checks={checks}')
    print('All checks passed.')
