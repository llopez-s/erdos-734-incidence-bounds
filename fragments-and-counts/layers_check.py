"""Exact finite checks for Arbitrary fragments on Frobenius graphs.

Python 3.10+ standard library. Place planes_check.py in this directory.
All sums are integral. A character value is represented by its exponent
of a primitive p-th root. We keep all p coefficients until comparison.
No asymptotic inference or floating-point equality is used.
"""
from collections import Counter, defaultdict
from itertools import product
from math import gcd
from random import Random

from planes_check import Field


def geometry(F, r, stats):
    q,p,V = F.q,F.p,F.V
    A,M,S = F.add,F.mul,F.sub
    sig = p**r
    k = p**gcd(F.m,r)
    T = [F.power(x,sig-1) for x in V]
    P = [F.power(x,sig) for x in V]
    D = [[S(T[A[x][w]],T[x]) for x in V] for w in V]
    d1 = Counter(D[1])
    assert max(d1.values()) <= min(sig,2*q//sig)
    for x in V:
        c = D[1][x]
        assert P[x] == S(M[S(1,c)][x],M[c][M[x][x]])
        if x and c not in (0,1):
            for y in range(1,q):
                if x == y or D[1][y] != c:
                    continue
                a = M[y][F.inv[x]]
                den = S(P[a],M[a][a])
                assert den
                B = M[S(P[a],a)][F.inv[den]]
                u = M[S(1,c)][F.inv[c]]
                assert B not in (0,1) and x == M[u][B]
                assert M[P[u]][M[P[B]][A[1][u]]] == M[S(B,M[B][B])][M[u][u]]
                stats["one-variable equations"] += 1
    energy = sum(n*n for w in V for n in Counter(D[w]).values())
    assert energy == q*q+(q-1)*sum(n*n for n in d1.values())

    # W[v,u] = sum of squares of N_{f,g}(d,e) at d-e=v and f-g=u.
    weights = Counter()
    ordinary_max = 0
    for d,e in product(V,repeat=2):
        N = Counter()
        for x,y in product(V,repeat=2):
            f = S(T[x],T[y])
            g = S(T[A[x][d]],T[A[y][e]])
            N[f,g] += 1
            if not d or not e:
                continue
            u,v = M[x][F.inv[d]],M[y][F.inv[e]]
            if u == v:
                continue
            a,b = T[d],F.neg[T[e]]
            L = A[M[S(g,f)][M[u][v]]][M[S(g,b)][u]]
            L = A[A[L][M[S(g,a)][v]]][S(S(g,a),b)]
            assert M[P[u]][M[a][S(u,v)]] == M[u][S(L,M[f][v])]
            assert M[P[v]][M[b][S(v,u)]] == M[v][S(L,M[f][u])]
            stats["two-variable equations"] += 1
        for (f,g),n in N.items():
            assert n <= q*k
            weights[S(d,e),S(f,g)] += n*n
            if d == e == 0:
                continue
            if d and e:
                a,b = T[d],F.neg[T[e]]
                if A[a][b] == 0 and f == g == 0:
                    continue
                if a == b and f in (a,A[a][a]) and g in (a,A[a][a]):
                    continue
            ordinary_max = max(ordinary_max,n)
        stats["shift pairs"] += 1

    sets = {}
    for w,t in product(range(1,q),repeat=2):
        B = [(x,y) for x,y in product(V,repeat=2) if D[w][x] == D[t][y]]
        assert len(B) <= sum(i*i for i in d1.values())
        if q <= 9:
            sets[w,t] = B
        if T[w] in (T[t],F.neg[T[t]]):
            continue
        occ = Counter()
        for x,y in B:
            u,v = S(x,y),S(T[x],T[y])
            occ[u,v] += 1
            if v:
                assert u
                assert P[x] == S(M[T[u]][x],M[M[v][F.inv[u]]][M[x][S(x,u)]])
                stats["nonvertical identities"] += 1
        assert all(m <= (2 if v else k*k) for (u,v),m in occ.items())
        if sig == 3:
            for a in V:
                assert max(Counter(S(S(T[x],T[y]),M[a][S(x,y)])
                                   for x,y in B).values(),default=0) <= 2
    print("q, sigma, graph energy, max N outside exceptions:",q,sig,energy,ordinary_max)
    return T,D,weights,sets


def cyclic_mul(a,b):
    p = len(a)
    return [sum(ai*b[(i-j)%p] for j,ai in enumerate(a)) for i in range(p)]


def norm2(a):
    return cyclic_mul(a,a[:1]+a[:0:-1])


def integer(a):
    assert len(set(a[1:])) == 1
    return a[0]-a[1]


def addto(a,b):
    for i,x in enumerate(b):
        a[i] += x


def fourth(rows,p):
    # tr((B B*)^2) for unnormalized rows of unnormalized character sums.
    out = [0]*p
    for u in rows:
        for v in rows:
            prod = [0]*p
            for a,b in zip(u,v):
                if any(a) and any(b):
                    addto(prod,cyclic_mul(a,b[:1]+b[:0:-1]))
            addto(out,norm2(prod))
    return out


def checks(F,T,D,weights,sets,stats):
    q,p,V = F.q,F.p,F.V
    A,M,S = F.add,F.mul,F.sub
    # The first polynomial coefficient is a nonzero additive functional.
    # Multiplication by a field element therefore runs over every character.
    e = [[M[a][x] % p for x in V] for a in V]
    R = Random(647*q+sum(T))
    f = [[[R.randrange(-2,3) for _ in V] for _ in V] for _ in V]
    g0 = [[[sum(f[x][Y][i]*f[x][Y][A[i][l]] for Y in V)
            for l in V] for i in V] for x in V]
    autocorr = {}
    for v,u in product(V,repeat=2):
        left = sum(g0[x][i][l]*g0[A[x][v]][A[i][u]][l]
                   for x,i,l in product(V,repeat=3))
        right = sum(sum(f[x][Y][i]*f[A[x][v]][Z][A[i][u]] for i in V)**2
                    for x,Y,Z in product(V,repeat=3))
        assert left == right
        autocorr[v,u] = left
        stats["autocorrelations"] += 1
    total = [0]*p
    for s,t in product(V,repeat=2):
        rows = [[[0]*p for _ in V] for _ in V]
        for w,h in product(V,repeat=2):
            rows[w][D[w][h]][(e[s][T[h]]-e[t][h])%p] += 1
        n = [0]*p
        for l in V:
            r = [0]*p
            for x,i in product(V,repeat=2):
                r[(-e[s][i]-e[t][x])%p] += g0[x][i][l]
            addto(n,norm2(r))
        addto(total,cyclic_mul(fourth(rows,p),n))
        stats["zero-frequency blocks"] += 1
    assert integer(total) == q*q*sum(n*autocorr[key] for key,n in weights.items())

    for j,d in product(V,repeat=2):
        mat = [[f[x][A[d][M[j][x]]][A[j][T[S(y,x)]]] for y in V] for x in V]
        left = sum(sum(a*b for a,b in zip(t,u))**2 for t in mat for u in mat)
        right = 0
        for y,w in product(V,repeat=2):
            v = 0
            for x in V:
                row = f[x][A[d][M[j][x]]]
                v += row[A[j][T[S(y,x)]]]*row[A[j][T[S(A[y][w],x)]]]
            right += v*v
        assert left == right
        stats["operator fourth moments"] += 1

    def times(a,b):
        x,y,c = a
        u,v,d = b
        return (A[x][u],A[y][v],S(A[c][d],M[y][u]))

    def inv(a):
        x,y,c = a
        return (F.neg[x],F.neg[y],F.neg[A[c][M[y][x]]])

    for (w,t), pairs in sets.items():
        elems = [times((x,T[x],0),inv((y,T[y],0))) for x,y in pairs]
        prods = Counter(times(u,inv(v)) for u in elems for v in elems)
        energy = sum(m*m for m in prods.values())
        proj = Counter()
        for (x,y,c),m in prods.items():
            proj[x,y] += m
        central = sum(m*m for m in proj.values())
        total = [0]*p
        for xi in range(1,q):
            rows = [[[0]*p for _ in V] for _ in V]
            for z in V:
                for x,y,c in elems:
                    rows[z][A[z][y]][e[xi][S(c,M[z][x])]] += 1
            addto(total,fourth(rows,p))
            for z in V:
                hits = [[0]*p for _ in V]
                for h in V:
                    for H in V:
                        if D[w][h] == D[t][H]:
                            target = S(A[z][T[h]],T[H])
                            hits[target][e[xi][S(M[target][H],M[z][h])]] += 1
                assert hits == rows[z]
            stats["group matrix products"] += 1
        assert integer(total) == q*(q*energy-central)
        stats["group fourth moments"] += 1

    for a,b in product(V,repeat=2):
        if a == b:
            continue
        for j in V:
            Y = [A[M[a][M[x][T[x]]]][M[j][x]] for x in V]
            for x,y in product(V,repeat=2):
                if x == y:
                    continue
                i = A[j][M[S(a,b)][T[S(y,x)]]]
                assert S(Y[x],Y[y]) == A[M[b][S(M[x][T[x]],M[y][T[y]])]][M[i][S(x,y)]]
                stats["slope changes"] += 1


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    stats = Counter()
    for p,m in [(2,3),(3,2),(2,4),(5,2),(3,3),(2,5)]:
        F = Field(p,m)
        for r in range(1,m):
            if p**r <= 2:
                continue
            data = geometry(F,r,stats)
            if F.q <= 9:
                checks(F,*data,stats)
    for name,value in sorted(stats.items()):
        print(f"{name}: {value}")


if __name__ == "__main__":
    main()
