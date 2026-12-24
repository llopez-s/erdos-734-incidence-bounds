"""Exact, constructive checks for rational-games.tex. Python 3.10+.

The large binary game is stored as integer entries with an implicit
circulant replacement. No dense expanded game is needed for verification.
The two probability strategies are verified against every pure choice.
"""
from fractions import Fraction as F
from math import ceil, floor
import argparse


def dot(u, v):
    assert len(u) == len(v)
    return sum(a*b for a, b in zip(u, v))


def put(d, i, v):
    d[i] = d.get(i, 0) + v
    if not d[i]:
        del d[i]


def evaluate(y, form):
    return sum(y[i]*v for i, v in form.items())


def perms(ds, k):
    out = []
    for odd in (0, 1):
        a, b = [], []
        for digit in ds:
            delta = (digit+odd)//2
            x = next(j for j in range(k-delta) if j+delta not in a and j not in b)
            a.append(x+delta)
            b.append(x)
        for h in (a, b):
            h.extend(sorted(set(range(k))-set(h)))
            assert sorted(h) == list(range(k))
            out.append(h)
    assert all(out[0][i]-out[1][i]+out[2][i]-out[3][i] == d for i, d in enumerate(ds))
    return out


def plus(y, values):
    ids = list(range(len(y), len(y)+len(values)))
    y.extend(values)
    return ids


def auxiliary(y, root, value, k, ell):
    digits = []
    f = value
    for _ in range(ell+1):
        d = floor(k*f)
        digits.append(d)
        f = k*f-d
    assert f == 0
    links = []
    a = y[root]
    ids = plus(y, [a/k]*k)
    # Represent E_S - (|S|/k) a as the average of cyclic differences
    # plus a multiple of the total-sum equation.
    for d, coeff in ((digits[0], 1), (k-1, -8)):
        for t in range(k):
            l = {idx: 1 for idx in ids[:d]}
            for i in range(d):
                put(l, ids[(i+t) % k], -1)
            links.append((F(coeff, k), l))
        l = {idx: 1 for idx in ids}
        l[root] = -1
        links.append((F(coeff*d, k), l))
    hlist = perms(digits[1:], k)
    v = [a/k**i if i <= ell else F(0) for i in range(1, k+1)]
    vid = plus(y, v)
    for g, h in enumerate(hlist):
        sign = (-1)**g
        H = [[(-1)**((j & (label ^ h[0])).bit_count()) for label in h] for j in range(k)]
        assert all(row[0] == 1 for row in H)
        assert sum(abs(dot(row, h)) for row in H) <= k*k
        u = [dot(row, v) for row in H]
        uid = plus(y, u)
        assert min(u) >= 0 and sum(u) == a
        # The unused coordinates of h are retained in b and Hb.
        b = [F(i, k*k) for i in h]
        for j in range(ell-2, -1, -1):
            b[j] += b[j+1]/k
        hb = [dot(row, b) for row in H]
        assert sum(map(abs, b+hb)) <= 4
        for j in range(k):
            l = dict(zip(vid, H[j]))
            put(l, uid[j], -1)
            links.append((sign*hb[j], l))
            l = {uid[i]: H[i][j] for i in range(k)}
            if 0 < j < ell:
                put(l, vid[j-1], -1)
            if j == 0:
                put(l, root, -1)
            links.append((sign*b[j], l))
    c = [[sum((-1)**g for g, h in enumerate(hlist) if j <= h[i]) for i in range(k)]
         for j in range(1, k)]
    bvals = [8*a+dot(row, v) for row in c]
    z = [val-sum(bvals)/k for val in bvals]
    assert min(z) >= 0 and sum(z) <= 8*a
    zid = plus(y, z)
    for j in range(k-1):
        l = {idx: 1 for idx in zid}
        put(l, zid[j], 1)
        put(l, root, -8)
        for i in range(k):
            put(l, vid[i], -c[j][i])
        links.append((F(1, k), l))
    J = {idx: 1 for idx in ids[:digits[0]]+zid}
    for idx in ids[:-1]:
        put(J, idx, -8)
    assert evaluate(y, J) == value*a
    assert sum(abs(w) for w, _ in links) <= 35
    assert sum(y[ids[0]:]) <= 14*a
    residual = J.copy()
    put(residual, root, -value)
    for w, l in links:
        assert not evaluate(y, l)
        assert all(isinstance(z, int) and abs(z) <= 8 for z in l.values())
        for i, v_ in l.items():
            put(residual, i, -w*v_)
    assert not residual
    return links, J


def encode(x):
    assert 0 <= x <= 1
    k = 8
    while k**(k//8+1) < 4*x.denominator:
        k *= 2
    ell = k//8
    d = k**(ell+1)
    n = d//(2*x.denominator)
    f = F(n*x.denominator, d)
    assert F(1, 4) <= f <= F(1, 2)
    y = [F(1), x]
    left, jl = auxiliary(y, 0, f*x, k, ell)
    right, jr = auxiliary(y, 1, f, k, ell)
    forms = [(w/f, l) for w, l in left]+[(-w/f, l) for w, l in right]
    j = jr.copy()
    for i, val in jl.items():
        put(j, i, -val)
    forms.append((1/f, j))
    y.append(40+x-sum(y))
    fill = {i: 1 for i in range(len(y))}
    put(fill, 0, -40)
    put(fill, 1, -1)
    forms.append((F(1), fill))
    assert min(y) >= 0 and sum(y) == 40+x
    assert len(y) == 14*k+1 and len(forms) <= 22*k+9
    assert sum(abs(w) for w, _ in forms) <= 400
    residual = {i: F(1) for i in range(len(y))}
    put(residual, 0, -(40+x))
    for w, l in forms:
        assert evaluate(y, l) == 0
        assert all(isinstance(val, int) and abs(val) <= 40 for val in l.values())
        for i, val in l.items():
            put(residual, i, -w*val)
    assert not residual
    return y, forms, k


def build(p, rho):
    assert 0 < rho < F(1, 2) and rho <= p <= 1-rho
    M = ceil(65536/rho)
    L = floor(M*p)-1
    R = M*p-L
    a = ceil(40*R)
    x = a/R-40
    y, forms, k = encode(x)
    u = [z/sum(y) for z in y]
    base = [L+a]+[L]*(len(u)-1)
    v = [R*abs(w)/1024 for w, _ in forms]
    v.insert(0, 1-sum(v))
    cols = [{}]
    for w, l in forms:
        mult = 1024*((w > 0)-(w < 0))
        cols.append({i: mult*val for i, val in l.items()})
    return u, v, base, cols, M, k


def verify(p, result):
    u, v, base, cols, M, k = result
    assert min(u+v) >= 0 and sum(u) == sum(v) == 1
    assert len(base) == len(u) and len(cols) == len(v)
    values = base.copy()
    assert min(base) >= 0 and max(base) <= M
    # Each m-entry will be replaced by a circulant whose first row
    # starts with m ones. Pure moves at any cyclic index have the same
    # expectation under the uniformly lifted strategies.
    mean = dot(u, base)
    for prob, col in zip(v, cols):
        assert mean+evaluate(u, col) == M*p
        for i, delta in col.items():
            assert isinstance(delta, int) and 0 <= base[i]+delta <= M
            values[i] += prob*delta
    assert set(values) == {M*p}
    return k, len(u), len(v), M


def circulant_entry(result, i, j):
    u, v, base, cols, M, _ = result
    assert 0 <= i < len(u)*M and 0 <= j < len(v)*M
    r, a = divmod(i, M)
    c, b = divmod(j, M)
    return int((b-a) % M < base[r]+cols[c].get(r, 0))


def budget(s):
    """Compressed histogram, without constructing tables or blocks."""
    q = s*s
    def choose2(n):
        return n*(n-1)//2
    def choose3(n):
        return n*(n-1)*(n-2)//6
    K, high = (2*q+2)//3, 3*q//4
    H = choose3(high+1)-choose3(K)
    N = choose2(q*q)
    m, residual = divmod(N, H)
    a, r = divmod(residual, choose2(K))
    c, d = divmod(r, K)
    changes = [a-c+d, c-2*d, d]
    assert K+2 <= high and m > 10*q
    assert min(m+u for u in changes) > 0
    assert m*H + sum(u*choose2(K+i) for i, u in enumerate(changes)) == N
    assert max([m]+[m+u for u in changes]) <= 100*q
    return K, high, m, changes


def diagonal(s, p):
    denominators = [1]
    rest = 1/p - 1
    while rest:
        k = ceil(1/rest)
        if k > s:
            break
        denominators.append(k)
        rest -= F(1, k)
    assert 0 <= rest <= F(1, s)
    assert sum(denominators) <= 3*s
    v = 1/sum(F(1, k) for k in denominators)
    counts = [floor(s*v/k) for k in denominators]
    for i in range(s-sum(counts)):
        counts[i] += 1
    assert sum(counts) == s
    mean = sum(k*c*c for k, c in zip(denominators, counts))*F(1, s*s)
    error = sum(c*(k*c-s*mean)**2 for k, c in zip(denominators, counts))*F(1, s**3)
    assert abs(mean-p) <= F(4, s) and error <= F(6, s)
    return denominators, counts


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("p", nargs="?", type=F, help="rational a/b")
    ap.add_argument("--rho", type=F, default=F(1, 5))
    args = ap.parse_args()
    if args.p is not None:
        result = build(args.p, args.rho)
        k, a, b, M = verify(args.p, result)
        print("Verified", args.p, "k", k, "binary dimensions", a*M, b*M)
        return
    for x in (F(0), F(1), F(1, 2), F(3, 17), F(79, 83)):
        encode(x)
    print("Five rational encodings including 0 and 1.")
    targets = sorted({F(a, b) for b in range(2, 12) for a in range(1, b)
                      if F(1, 5) <= F(a, b) <= F(4, 5)})
    targets += [F(37, 101), F(2039, 4001), F(1000000007, 3000000001),
                F(10**26+13, 3*10**26+17)]
    used = set()
    for p in targets:
        result = build(p, F(1, 5))
        used.add(verify(p, result)[0])
    print("Verified games", len(targets), "k values", sorted(used))
    # Materialize small circulants separately to catch indexing and
    # boundary errors without constructing the giant binary matrix.
    count = 0
    for M in range(1, 22):
        for j in range(M+1):
            toy = ([1], [1], [j], [{}], M, None)
            A = [[circulant_entry(toy, x, y) for y in range(M)] for x in range(M)]
            assert set(map(sum, A)) == set(map(sum, zip(*A))) == {j}
            count += 1
    print("Circulants", count)
    for s in range(9, 10010):
        budget(s)
    print("Exact pair budgets 10001")
    for s in [9, 25, 100, 251, 1000, 10000, 10**6, 10**9]:
        for i in range(101):
            diagonal(s, F(2, 3)+F(i, 1200))
    print("Diagonal tables 808")
    print("All checks passed.")


if __name__ == "__main__":
    main()
