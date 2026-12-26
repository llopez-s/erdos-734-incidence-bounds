"""Exact finite checks for Induced matchings and block multiplicities.

Run with Python 3.10+ and assertions enabled. No third-party packages.
The finite tests do not establish the asymptotic estimates.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
import random


def plane(q, poly=0):
    def mul(a, b):
        if not poly:
            return a*b % q
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a >= q:
                a ^= poly
        return c

    A = range(q)
    def val(i, x, j):
        if poly:
            return mul(i, x) ^ j
        return (i*x + j) % q

    return [tuple(x*q+val(i, x, j) for x in A) for i in A for j in A] + [
        tuple(x*q+y for y in A) for x in A]


def restrict(blocks, rows):
    idx = {x:i for i, x in enumerate(rows)}
    return [b for B in blocks if len(b := tuple(idx[x] for x in B if x in idx)) >= 2]


def basic(n, blocks):
    pairs = Counter(t for B in blocks for t in combinations(sorted(B), 2))
    assert set(pairs) == set(combinations(range(n), 2))
    assert set(pairs.values()) == {1}
    k = sorted(map(len, blocks), reverse=True)
    b = Counter(k)
    M = max(b.values())
    assert k[0] < n
    # Solve H=sum (k-H)_+/(k-1) by inserting one size at a time.
    num, den = F(0), F(1)
    for z in k:
        if z <= num/den:
            break
        num += F(z, z-1)
        den += F(1, z-1)
    H = num/den
    w = [max(0, z-H)/(z-1) if z > H else F(0) for z in k]
    assert H == sum(w)
    assert sum(a*z for a,z in zip(w,k)) == H**2+sum((z-1)*a**2 for a,z in zip(w,k)) <= n
    cap = isqrt(100*n)
    assert k[0] <= cap
    D = sum((M-b[z])*z*(z-1) for z in range(2, isqrt(n)//2+1))
    for B in [F(1,2), F(3,2)]:
        def score(z):
            return z*(z-1) - B*n*max(0, z-H)**2/(z-1)
        upper = M*sum(max(0, score(z)) for z in range(2, cap+1)) + B*n*(n-H**2)
        assert n*(n-1) <= upper - (D if 4*H**2 >= n else 0)
    return len(pairs)


def private(n, blocks, rng, flips, union=False):
    # G is the noisy support. H marks its true incidences.
    cols = [sum(1 << x for x in B) for B in blocks]
    noisy = cols.copy()
    for pos in rng.sample(range(n*len(cols)), flips):
        j, x = divmod(pos, n)
        noisy[j] ^= 1 << x
    active = [[j for j, b in enumerate(cols) if b & noisy[j] & (1 << x)] for x in range(n)]
    if union:
        noisy = [u | v for u,v in zip(noisy,cols)]
    Gdeg = [sum(bool(b & (1 << x)) for b in noisy) for x in range(n)]
    first, second = [0]*n, [0]*n
    selected_ok, ok = 0, 0
    best, worst = 0, n
    # Probability 1/3 per row. Integer numerators for denominator 3**n.
    for mask in range(1 << n):
        w = 2**(n-mask.bit_count())
        induced = []
        for x, row in enumerate(active):
            others = mask & ~(1 << x)
            choices = [j for j in row if not (noisy[j] & others)]
            h = len(choices)
            first[x] += w*h
            second[x] += w*h*h
            if h:
                ok += w
                if mask >> x & 1:
                    induced.append((x, choices[0]))
                    selected_ok += w
        assert len(set(j for x,j in induced)) == len(induced)
        assert all((noisy[j] & mask) == (1 << x) for x,j in induced)
        if union:
            assert all((cols[j] & mask) == (1 << x) for x,j in induced)
        best = max(best, len(induced))
        worst = min(worst, len(induced))
    assert 3*selected_ok == ok and worst == 0
    var = F(0)
    for x, row in enumerate(active):
        others = [noisy[j] & ~(1 << x) for j in row]
        f = sum(F(2, 3)**u.bit_count() for u in others)
        g = sum(F(2, 3)**(u | v).bit_count() for u in others for v in others)
        assert f == F(first[x], 3**n)
        assert g == F(second[x], 3**n)
        var += g-f*f
    # An upper bound from the actual degree sequence in (cov).
    assert 0 <= var <= sum(Gdeg) + F(1,3)*sum(d*(d-1) for d in Gdeg)
    return 1 << n, best


def rank_mod_two(rows):
    basis = {}
    for value in rows:
        while value:
            lead = value.bit_length()
            if lead not in basis:
                basis[lead] = value
                break
            value ^= basis[lead]
    return len(basis)


def rectangles(n, blocks, p, k, rng=None):
    a = (n+p-1)//p
    b = len(blocks)
    l = (b+k-1)//k
    Y, J = list(range(n)), list(range(b))
    if rng is not None:
        rng.shuffle(Y)
        rng.shuffle(J)
    flat = [0]*(a*l)
    data = [(divmod(Y[x], p), divmod(J[j], k))
            for j,B in enumerate(blocks) for x in B]
    for (x,y),(i,j) in data:
        flat[x*l+i] |= 1 << (y*k+j)
    r = rank_mod_two(flat)
    if rng is None:
        assert k == p and r == 2*p-1
    for flip in range(2):
        groups = {}
        for (x,y),(i,j) in data:
            if flip:
                x,y,i,j = y,x,j,i
            sub = groups.setdefault((x,j), {})
            sub[y] = sub.get(y,0) | 1 << i
        E = D1 = D2 = trace = 0
        for mat in groups.values():
            assert rank_mod_two(mat.values()) <= r
            deg = Counter()
            for y,row in mat.items():
                E += row.bit_count()
                D1 += row.bit_count()**2
                for z,other in mat.items():
                    common = (row & other).bit_count()
                    if y != z:
                        assert common <= 1
                    trace += common**2
                while row:
                    bit = row & -row
                    deg[bit] += 1
                    row ^= bit
            D2 += sum(t*t for t in deg.values())
        assert E == len(data)
        assert trace == D1+D2-E
        u,v = (a,k) if flip else (p,l)
        assert D1 <= E + b*(v-1) and D2 <= E + n*(u-1)
    return r


def run():
    rng = random.Random(734)
    pairs = configs = cuts = 0
    for q,poly in [(2,3), (3,0), (4,7), (5,0), (7,0), (8,11), (16,19), (32,37)]:
        n = q*q
        B = plane(q,poly)
        pairs += basic(n, B)
        if q <= 4:
            best = []
            for e,union in [(0,False),(q,False),(2*q*q,False),(2*q*q,True)]:
                visits, b = private(n,B,rng,e,union)
                configs += visits
                best.append(b)
            print('q', q, 'largest sampled matchings', best)
        if poly:
            ranks = [rectangles(n,B,1<<i,1<<i) for i in range(q.bit_length())]
            print('q', q, 'binary ranks', ranks)
            cuts += len(ranks)
        for t in range(1,5):
            n1 = n - rng.randrange(0, max(1,n//3))
            if n1 < 4:
                continue
            B1 = restrict(B, rng.sample(range(n), n1))
            pairs += basic(n1,B1)
            rectangles(n1,B1, max(1, q*t//2), max(1, q*(5-t)//2), rng)
            cuts += 1
    print('unordered pairs', pairs, 'row subsets', configs, 'indexings', cuts)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    run()
