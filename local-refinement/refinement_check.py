"""Finite checks for Local refinements in linear spaces.

Python 3.10+ standard library. Run without -O. These checks use exact
arithmetic. They do not prove an asymptotic bound.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import isqrt
from random import Random


def pairs(k):
    return k * (k - 1)


def check_packing(n, blocks):
    """Check all unordered pairs on a labelled n-set."""
    seen = bytearray(n*n)
    for block in blocks:
        assert 2 <= len(block) < n and len(set(block)) == len(block)
        assert 0 <= min(block) <= max(block) < n
        for x, y in combinations(sorted(block), 2):
            assert not seen[n*x+y]
            seen[n*x+y] = 1
    unused = pairs(n) - 2*sum(seen)
    assert unused == pairs(n) - sum(pairs(len(b)) for b in blocks)
    return unused


def windows(blocks):
    counts = Counter(isqrt(len(b)) for b in blocks)
    return max(Fraction(v, 2*j+1) for j, v in counts.items())


def four(t):
    F = range(t)
    q, n = t**2, t**4
    squares = {i*i % t for i in F}
    lam = 2*next(i for i in F if i not in squares) % t
    index = {x:i for i,x in enumerate(product(F, repeat=4))}
    blocks = []
    # Enumerate independently of the recovery formula for (z,j).
    for j,a,b,c in product(F, repeat=4):
        blocks.append([index[x, (s+a)%t, (s*s+lam*j*x+b)%t, ((j+x)*s+c)%t]
                       for x,s in product(F, repeat=2)])
    for x,s in product(F, repeat=2):
        blocks.append([index[x,s,v,w] for v,w in product(F, repeat=2)])
    assert len(blocks) == q*q+q and set(map(len, blocks)) == {q}
    assert check_packing(n, blocks) == 0
    assert windows(blocks) == Fraction(q*q+q, 2*t+1)
    E = D = 0
    for x in F:
        host = Counter(frozenset(index[x,s,((s-b)**2+c)%t,(d*s+e)%t] for s in F)
                       for b,c,d,e in product(F, repeat=4))
        assert len(host) == t**4
        cell = {idx for pt,idx in index.items() if pt[0] == x}
        for block in blocks:
            trace = cell.intersection(block)
            if len(trace) < 2:
                continue
            if len(trace) == q:
                assert len({(i // q) % t for i in trace}) == 1
                E += pairs(len(trace))
            else:
                key = frozenset(trace)
                assert host[key] == 1
                host[key] -= 1
        D += sum(host.values()) * pairs(t)
    assert D == 0 and E == t*t*pairs(t*t)
    print(f"t={t} blocks={len(blocks)} unordered pairs={pairs(n)//2} D={D} E={E}")


def affine_value(q, a, x, b):
    # Polynomial bases for the square fields used in the paper.
    if q == 16:
        v = b
        while x:
            if x & 1:
                v ^= a
            x >>= 1
            a = (a << 1) ^ (0b10011 if a & 8 else 0)
        return v
    p = isqrt(q)
    assert p*p == q and p in (5,7)
    d = 2 if p == 5 else 3  # u^2=d, a nonsquare in F_p
    i,j = divmod(a,p)
    k,l = divmod(x,p)
    m,n = divmod(b,p)
    return ((i*l+j*k+m)%p)*p + (i*k*d+j*l+n)%p


def shortened(q, L, t):
    assert L*L == q and L <= t <= q//4
    for a in range(1,q):
        assert len({affine_value(q,a,x,0) for x in range(q)}) == q
    rng = Random(734)
    blocks = []
    D = 0
    for a,b in product(range(q), repeat=2):
        full = [x*q + affine_value(q,a,x,b) for x in range(q)]
        j = (a*q+b) % (t+1)
        keep = set(rng.sample(full, q-j))
        blocks.append(keep)
        for start in range(0,q,L):
            host = set(full[start:start+L])
            D += pairs(len(host)) - pairs(len(keep & host))
    U = check_packing(q*q, blocks)
    assert D <= 2*t*q*q*L
    assert U == q*pairs(q)+sum(pairs(q)-pairs(len(b)) for b in blocks)
    assert 2*U <= q**4
    assert windows(blocks) <= max(Counter(map(len,blocks)).values()) == (q*q+t)//(t+1)
    print(f"shortened q={q} L={L} t={t} D={D} U={U} W={windows(blocks)}")


def weighted():
    rng = Random(734)
    q, n = 7, 49
    affine = [{x*q+(a*x+b)%q for x in range(q)}
              for a,b in product(range(q), repeat=2)]
    rows = [set(range(i,i+q)) for i in range(0,n,q)]
    for _ in range(40):
        blocks = [set(rng.sample(sorted(b), rng.randrange(2,q+1)))
                  for b in affine+rows if rng.randrange(4)]
        U = check_packing(n, blocks)
        covered = {p for b in blocks for p in combinations(sorted(b),2)}
        missing = [p for p in combinations(range(n),2) if p not in covered]
        assert U == 2*len(missing)
        degrees = Counter(x for b in blocks for x in b)
        cells = [set(rng.sample(range(n),rng.randrange(10,n)))
                 for _ in range(rng.randrange(1,9))]
        weights = [rng.randrange(1,8) for _ in cells]
        scale = Fraction(n, sum(w*len(c) for c,w in zip(cells,weights)))
        f = [scale*sum(w for c,w in zip(cells,weights) if z in c)
             for z in range(n)]
        assert sum(f) == n
        T = max(f)
        I = sum(map(len,blocks))
        If = sum(f[z]*degrees[z] for z in range(n))
        def gram(g):
            assert sum(g) == 0
            lhs = sum(sum(g[z] for z in b)**2 for b in blocks)
            rhs = sum((degrees[z]-1)*g[z]**2 for z in range(n))
            rhs -= 2*sum(g[x]*g[y] for x,y in missing)
            assert lhs == rhs
            return lhs
        Vf = gram([v-1 for v in f])
        assert Vf <= T*If + I + (T>1)*T*U
        V = sum(w*scale*gram([int(z in c)-Fraction(len(c),n) for z in range(n)])
                for c,w in zip(cells,weights))
        assert V <= If + Fraction(max(map(len,cells)),n)*(I+2*T*U)
    print("weighted Gram identities and bounds: 40 packings")


def deficit():
    # Exhaustive packings on one labelled support, including empty lists.
    def visit(available, packing):
        h = 5
        b = len(packing)
        D = pairs(h)-sum(pairs(len(p)) for p in packing)
        assert D >= 0
        for piece in packing:
            s = len(piece)
            v = h-s
            assert max(0, s*v-D-b)**2 <= b*v*v
        count = 1
        for i,piece in enumerate(available):
            tail = [a for a in available[i+1:] if len(a & piece) <= 1]
            count += visit(tail,packing+[piece])
        return count
    total = visit([set(p) for k in range(2,6)
                   for p in combinations(range(5),k)], [])
    print(f"local deficit inequality: {total} packings on five points")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for prime in (3, 5, 7):
        four(prime)
    for q in (16,25,49):
        for t in range(isqrt(q),q//4+1):
            shortened(q,isqrt(q),t)
    weighted()
    deficit()
