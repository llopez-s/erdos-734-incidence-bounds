"""Exact finite checks for Pair coverage within cells. Python 3.10+.

The upper-bound lemma can pair all line slots across consecutive pairs of
parallel classes. Thus in each pair the two lines meet in a point.
The full size distributions below are computed with integer convolutions.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb, isqrt

def prime(p):
    return p >= 2 and all(p%d for d in range(2, isqrt(p)+1))

def add(x, y):
    out = [0]*max(len(x), len(y))
    for a in (x, y):
        for i, z in enumerate(a):
            out[i] += z
    return out

def convolve(x, y):
    out = [0]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                out[i+j] += a*b
    return out

def slot_counts(L, p):
    # A and B intersect. Select the common point, points from A and B
    # outside their intersection, and the remaining points.
    pair = Counter()
    for e in range(2):
        for a in range(min(p-1, L-e)+1):
            for b in range(min(p-1, L-e-a)+1):
                pair[a+e, b+e] += (comb(p-1, a)*comb(p-1, b)*
                                    comb((p-1)**2, L-e-a-b))
    n = comb(p*p, L)
    assert sum(pair.values()) == n
    assert all(v == pair[b, a] for (a, b), v in pair.items())
    # Small independent check by enumerating the actual subsets.
    if n <= 20000:
        h = Counter((sum(i < p for i in S), sum(i%p == 0 for i in S))
                    for S in combinations(range(p*p), L))
        assert h == pair
    delta = Q(sum(v*abs(a-b) for (a,b),v in pair.items()), n)
    assert delta > 0
    var = Q(sum(v*(a-b)**2 for (a,b),v in pair.items()), n)
    assert var == Q(2*(p-1)*L*(p*p-L), p*p*(p*p-1))
    small, large = [0]*(p+1), [0]*(p+1)
    for (a,b),v in pair.items():
        small[min(a,b)] += v
        large[max(a,b)] += v
    for i in range(p+1):
        a = comb(p,i)*comb(p*p-p,L-i) if i<=L else 0
        assert small[i]+large[i] == 2*a
    return ([3*a+b for a,b in zip(small, large)],
            [a+3*b for a,b in zip(small, large)], 4*n, delta)

@lru_cache(None)
def prime_counts(L, t, p):
    x, y, den, delta = slot_counts(L,p)
    # A uniform bias U in [1/4,3/4] interpolates the two endpoint
    # distributions x and y. After mixing, the number of draws made
    # from y is uniform on 0,...,t by the elementary beta integral.
    yp, total = [1], [1]
    for _ in range(t):
        yp = convolve(yp, y)
        total = add(yp, convolve(x, total))
    assert sum(total) == (t+1)*den**t
    b = {k:Q(p*(p+1)*v, sum(total))
         for k,v in enumerate(total) if k>=2 and v}
    # Var(U) = 1/48. Both slots have the same integrated distribution.
    eta = Q(1,p) + Q(p*(p+1),48*L**2)*delta**2
    assert excess(b,L,t) == eta
    return b, eta

def excess(b,L,t):
    # Subtract exact within-cell ordered pair counts and normalize.
    return (sum(v*k*(k-1) for k,v in b.items())-t*L*(L-1))/(
        t*(t-1)*L**2) - 1

def mix(x, y, prob):
    return {k:x.get(k,0)*(1-prob)+y.get(k,0)*prob
            for k in set(x)|set(y)}

@lru_cache(None)
def auxiliary(L,t):
    primes = [p for p in range(2,isqrt(16*L)+1)
              if 4*L <= p*p and prime(p)]
    assert primes
    total, eta = {}, Q(0)
    for i,p in enumerate(primes,1):
        b, e = prime_counts(L, t, p)
        total = mix(total,b,Q(1,i))
        eta += e/len(primes)
    assert excess(total,L,t) == eta > 0
    return total, eta

def cube_root(v):
    x=0
    while (x+1)**3 <= v:
        x+=1
    return x

def construct(L,t,windows):
    r=L*t
    if t == 1 or (t*t<=L and not windows) or (windows and t<=L):
        return {r:Q(1)}
    if L < 16:
        choices = range((t+3)//4, t//2+1)
        widths = (1,1)
    elif windows:
        D=t//L
        choices = range(D,2*D)
        widths = (L//2,1)
    else:
        D=max(t//L, cube_root(t*t//L))
        choices = range(D,2*D)
        widths = (min(L,D),)*2
    low = Counter()
    for d in choices:
        assert 1 <= d <= t//2
        for g,h in zip((d,t-d), widths):
            assert 0 < h <= t-g+1
            for i in range(h):
                low[g*L+i] += Q(1,len(choices)*h)
    gamma = -excess(low,L,t)
    assert sum(low.values()) == 2 and gamma > 0
    high, eta = auxiliary(L,t)
    b = mix(low, high, gamma/(gamma+eta))
    assert excess(b,L,t) == 0 and min(b)>=2 and max(b)<=r
    return b

def statistics(b):
    h = Counter()
    for k,v in b.items():
        h[isqrt(k)] += v
    M=max(b.values())
    W=max(z/(2*j+1) for j,z in h.items())
    assert 0 < W <= M
    return M,W

def columns(p, degree):
    # degree 2 uses u^2=-1 at p=3 and u^2=u+1 at p=2.
    q = p**degree
    def plus(x,y):
        return (x+y)%p + p*((x//p+y//p)%p)
    def mul(x,y):
        a,b,c,d=x%p,x//p,y%p,y//p
        return (a*c-b*d)%p + p*((a*d+b*c+(p==2)*b*d)%p)
    V=range(q)
    assert all(len({mul(a,x) for x in V})==q for a in range(1,q))
    # Refine selected slopes by a near-pencil on the row set.
    cols=[]
    for a in V:
        if a%2 or q==2:
            cols.append((a,tuple(V)))
        else:
            cols.append((a,tuple(V)[1:]))
            cols.extend((a,(0,x)) for x in range(1,q))
    blocks = [tuple(x*q+j for j in V) for x in V]
    for a,S in cols:
        for b in V:
            blocks.append(tuple(x*q+plus(mul(a,x),b) for x in S))
    seen = Counter(e for B in blocks for e in combinations(sorted(B),2))
    assert len(seen)==comb(q*q,2) and set(seen.values()) == {1}
    law = None
    for x in V:
        for y in V:
            if x == y or x//p != y//p:
                continue
            c=Counter(tuple(i for i,(a,_) in enumerate(cols)
                            if plus(mul(a,y),b)==plus(mul(a,x),d))
                      for b in V for d in V)
            if law is None:
                law=c
            assert c==law
    b=Counter()
    for I,n in law.items():
        seen=Counter(e for i in I for e in combinations(cols[i][1],2))
        for x,y in combinations(V,2):
            if x//p==y//p:
                assert seen[x,y]==1
        for i in I:
            b[len(cols[i][1])] += Q(n,q*q)
    g=Counter(map(len,blocks))
    assert all(g[k] == q*q*b[k]+q*(k==q) for k in g)
    return (p,q,len(blocks),len(law))

if __name__ == "__main__":
    assert __debug__
    for a,d in [(2,1),(3,1),(5,1),(2,2),(3,2)]:
        print("columns (field order, rows, blocks, law support)", columns(a,d))
    print("cells  L  t    M of first law   W of second law  (display rounded)")
    tested=0
    for L,ts in [(2,[2,4,8]),(4,[2,3,7]),(9,[3,4,10]),
                 (16,[4,5,16,17]),(25,[5,6,26]),(36,[7,12])]:
        for t in ts:
            x,y = construct(L,t,False), construct(L,t,True)
            M,W = statistics(x)[0],statistics(y)[1]
            print("      %2d %2d   %12.7f    %12.7f"%(L,t,float(M),float(W)))
            for b in (x,y):
                assert sum(k*(k-1)*z for k,z in b.items())==L*t*(L*t-1)
            tested+=1
    print("checked parameter pairs",tested)
