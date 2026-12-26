"""Exact finite checks for Large intersecting families of binary quadratics.

Run with Python 3.10+ and assertions enabled. No floating point arithmetic.
For a primitive p-th root zeta a list c represents sum c[i]*zeta**i.
Two lists agree if their difference is constant, by the cyclotomic polynomial.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from odd_field import Field


def conv(a, b):
    p = len(a)
    out = [0]*p
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[(i+j) % p] += u*v
    return out


def conj(a):
    return a[:1]+a[:0:-1]


def same(a, b):
    assert len(a) == len(b)
    assert len({u-v for u, v in zip(a, b)}) == 1, (a, b)


def phases(F, weights, exps):
    t = [0]*F.p
    for w, e in zip(weights, exps, strict=True):
        t[e] += w
    return t


def fourth(F):
    q, p, U = F.q, F.p, F.U
    one = [1]+[0]*(p-1)
    G = phases(F, F.chi, F.ex)
    same(conv(G, G), [F.chi[F.neg[1]]*q]+one[1:])
    rng = Random(20261226+q)
    f = [rng.randrange(-5, 6) for _ in U]
    ls = [0]*p
    for P in F.V:
        exp = [F.ex[F.form(P, u)] for u in U]
        vals = phases(F, [1]*len(U), exp)
        if not any(P):
            same(vals, [q*q]+one[1:])
        elif F.disc(P):
            same(vals, [q*F.chi[F.disc(P)]]+one[1:])
        else:
            c = F.chi[P[0] or P[2]]
            same(vals, [q*c*x for x in G])
        v = phases(F, f, exp)
        r = conv(v, conj(v))
        ls = [a+b for a, b in zip(ls, conv(r, r))]
    # Orthogonal matrices enumerated from the norm and dot-product equations.
    orth = [(u, v) for u, v in product(U, repeat=2)
            if F.dot(u, u) == F.dot(v, v) == 1 and not F.dot(u, v)]
    assert len(orth) == 2*(q-F.chi[F.neg[1]])
    fibres = defaultdict(list)
    for i, u in enumerate(U):
        for j, v in enumerate(U):
            M = (u, v)
            gram = F.add((F.sq[u[0]], F.m[u[0]][u[1]], F.sq[u[1]]),
                         (F.sq[v[0]], F.m[v[0]][v[1]], F.sq[v[1]]))
            fibres[gram].append((M, f[i]*f[j]))
    total = sum(sum(w for _, w in items)**2 for items in fibres.values())
    same(ls, [q**3*total]+one[1:])
    for gram, items in fibres.items():
        (u, v), _ = items[0]
        if F.det(u, v):
            def image(c):
                return F.add(F.scale(c[0], u), F.scale(c[1], v))
            orbit = {(image(c), image(d)) for c, d in orth}
            assert len(orbit) == len(orth) and orbit == {M for M, _ in items}
        elif any(gram):
            assert len(items) <= 2*q
        else:
            assert len(items) == 1+(q*q-1)*(1+F.chi[F.neg[1]])
    return f, orth


def kernel(F, f, orth):
    # Compare both sides of the kernel Fourier transform after clearing q^4.
    U, q, p = F.U, F.q, F.p
    rng = Random(q)
    zero = (0, 0)
    index = {x:i for i, x in enumerate(U)}
    sc = [[index[F.scale(s, u)] for u in U] for s in F.K]
    add = [[index[F.add(x, y)] for y in U] for x in U]
    ex = [[F.ex[F.neg[F.dot(k, x)]] for x in U] for k in U]
    assert U[0] == zero
    J = range(q*q)
    plus = [add[sc[F.inv[2]][h]] for h in J]
    minus = [add[sc[F.neg[F.inv[2]]][h]] for h in J]

    def amb(h, k):
        return phases(F, [f[i]*f[j] for i, j in zip(plus[h], minus[h])], ex[k])

    chosen = [orth[0]]
    nonzero = [R for R in orth if R[0][0] and R[1][0]]
    if nonzero:
        chosen.append(rng.choice(nonzero))
    for (a, c), (b, d) in chosen:
        D = [[f[add[sc[a][x]][sc[c][v]]]*f[add[sc[b][x]][sc[d][v]]]
              for v in J] for x in J]
        K = [[sum(x*y for x, y in zip(l, r)) for r in D] for l in D]
        power = [0]*p
        for h in J:
            coeffs = [K[i][j] for i, j in zip(plus[h], minus[h])]
            for k in J:
                x = phases(F, coeffs, ex[k])
                y = conv(amb(sc[a][h], sc[a][k]), amb(sc[b][h], sc[b][k]))
                same(x, y)
                r = conv(x, conj(x))
                power = [a0+b0 for a0, b0 in zip(power, r)]
        same(power, [q*q*sum(x*x for row in K for x in row)]+[0]*(p-1))
    return q**4*len(chosen)


def signs(values):
    pos = neg = 0
    for i, x in enumerate(values):
        if x == 1:
            pos |= 1 << i
        if x == -1:
            neg |= 1 << i
    return pos, neg


def dot(yp, yn, zp, zn):
    return ((yp & zp).bit_count()+(yn & zn).bit_count()
            -(yp & zn).bit_count()-(yn & zp).bit_count())


def correlation(F):
    q, a, sub, m, sq, chi = F.q, F.a, F.sub, F.m, F.sq, F.chi
    stars = []
    squares = []
    for A, B, C in F.V:
        if A:
            t = m[4 % F.p][A]
            signs1 = signs(chi[a[sq[sub[b][B]]][m[t][sub[c][C]]]] for b, c in F.U)
            assert sum(v.bit_count() for v in signs1) == q*q-q
            assert signs1[0].bit_count()+q == q*(q+1)//2
            stars.append(signs1)
        if F.disc((A, B, C)):
            signs2 = signs(chi[sub[1][F.form((A, B, C), x)]] for x in F.U)
            assert sum(v.bit_count() for v in signs2) >= q*q-2*q
            squares.append(signs2)
    assert len(squares) == len(stars) == q*q*(q-1)
    mx = []
    for rows, bound in [(stars, q), (squares, 4*q)]:
        peak = max(abs(dot(*u, *v)) for u, v in combinations(rows, 2))
        assert peak <= bound
        mx.append(peak)
    return len(stars)*(len(stars)-1)//2, mx


def small_equality():
    F = Field(3)
    forms = [tuple(map(int, x)) for x in '000 222 010 021 210 120 200'.split()]
    words = [tuple(F.form(P, v) for v in F.args) for P in forms]
    assert [''.join(map(str, w)) for w in words] == '0000 2022 0120 1020 0012 0021 0222'.split()
    assert all(1 <= sum(x == y for x, y in zip(u, v)) <= 2 for u, v in combinations(words, 2))
    assert [max(Counter(z).values()) for z in zip(*words)] == [5, 5, 5, 3]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    small_equality()
    for q in (3, 5, 7, 9, 11):
        F = Field(q)
        f, orth = fourth(F)
        count = kernel(F, f, orth)
        pairs, peaks = correlation(F)
        print(f'q={q}: {q**3} Gauss sums, {count} kernel identities, '
              f'{pairs} pairs per model, maxima {peaks}')
    print('All checks passed.')
