"""Exact finite checks for Fragments of two affine planes related by Frobenius.

Python 3.10+ standard library, run without -O. These are tests of the
finite identities in the proof, with no asymptotic inference.
"""
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, lcm
from random import Random


class Field:
    """Find a polynomial basis over F_p by testing multiplication."""
    def __init__(self, p, m):
        self.p, self.m, self.q = p, m, p**m
        q = self.q
        self.V = range(q)
        self.D = [tuple(x//p**i % p for i in range(m)) for x in self.V]
        self.add = [[self.code(a+b for a,b in zip(u,v)) for v in self.D]
                    for u in self.D]
        self.neg = [row.index(0) for row in self.add]
        self.dot = [[sum(a*b for a,b in zip(u,v)) % p for v in self.D]
                    for u in self.D]
        for poly in self.D:
            if not poly[0]:
                continue
            self.poly = poly
            self.mul = []
            for u in self.D:
                row = [self.product(u, v) for v in self.D]
                if any(u) and len(set(row)) != q:
                    break
                self.mul.append(row)
            if len(self.mul) == q:
                break
        assert len(self.mul) == q
        self.inv = [0] + [row.index(1) for row in self.mul[1:]]

    def product(self, a, b):
        c = [0]*(2*self.m-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j] += x*y
        while len(c) > self.m:
            v = c.pop()
            for i,t in enumerate(self.poly, len(c)-self.m):
                c[i] -= t*v
        return self.code(c)

    def code(self, a):
        return sum((x % self.p)*self.p**i for i,x in enumerate(a))

    def power(self, a, n):
        y = 1
        for _ in range(n):
            y = self.mul[y][a]
        return y

    def sub(self, u, v):
        return self.add[u][self.neg[v]]


def characters(F, r, counts):
    q, p, V = F.q, F.p, F.V
    h = p**gcd(F.m,r)-1
    T = [F.power(u,p**r-1) for u in V]
    assert len(set(T[1:]))*h == q-1 and T[0] == 0
    reps, used = [], set()
    for a0 in range(1,q):
        if a0 in used:
            continue
        fibre = defaultdict(list)
        for u in range(1,q):
            fibre[F.mul[a0][T[u]]].append(u)
        assert not used.intersection(fibre)
        used.update(fibre)
        assert all(len(vs) == h for vs in fibre.values())
        w = [[0]*q for _ in V]
        for a, vs in fibre.items():
            for e in V:
                values = Counter(F.dot[e][v] for v in vs)
                assert all(values[i] == values[1] for i in range(1,p))
                w[e][a] = values[0]-values[1]
                assert w[e][a] in (-1,h)
                counts["character sums"] += 1
            for diff in range(1,q):
                slope = F.mul[a][T[diff]]
                assert sorted(F.mul[diff][v] for v in vs) == fibre[slope]
                counts["slope fibres"] += 1
        reps.append((a0,dict(fibre),w))
    assert len(reps) == h and len(used) == q-1
    return T, reps


def instance(F, r, mode, counts):
    q, p = F.q, F.p
    R = Random(10000*q+100*r+mode)
    points = [(x,y) for x in F.V for y in F.V if mode == 0 or R.randrange(5)]
    n = len(points)
    hosts = defaultdict(list)
    for i, (x,y) in enumerate(points):
        for j, t in enumerate((x,F.power(x,p**r))):
            for a in range(1,q):
                hosts[j,a,F.sub(y,F.mul[a][t])].append(i)
    used, parts = set(), defaultdict(list)
    keys = list(hosts)
    R.shuffle(keys)
    for L in keys:
        S = hosts[L][:]
        R.shuffle(S)
        C = []
        for i in S:
            if all((i,j) not in used for j in C) and R.randrange(5):
                C.append(i)
        if len(C) >= 2:
            parts[L].append(C)
            used.update((i,j) for i in C for j in C if i != j)
    R.shuffle(keys)
    for L in keys:
        for i,j in combinations(hosts[L],2):
            if (i,j) not in used and (mode != 2 or R.randrange(2)):
                parts[L].append([i,j])
                used.update(((i,j),(j,i)))
    assert sum(len(C)*(len(C)-1) for S in parts.values() for C in S) == len(used)
    counts["ordered partners"] += len(used)
    for S in parts.values():
        seen = set()
        for C in sorted(S,key=len,reverse=True):
            s = len(seen.intersection(C))
            assert s*len(C) <= 4*q
            counts["secondary occurrences"] += s
            seen.update(C)
    return points, parts, used


def check(F, r, data, mode, counts):
    T, reps = data
    q, p, V = F.q, F.p, F.V
    h = len(reps)
    points, parts, used = instance(F,r,mode,counts)
    n = len(points)
    rdeg = [0]*n
    edeg = [n-1]*n
    for blocks in parts.values():
        for C in blocks:
            for i in C:
                rdeg[i] += 1
                edeg[i] -= len(C)-1
    assert min(edeg) >= 0
    scale = [q+x+y for x,y in zip(rdeg,edeg)]
    common = lcm(*scale)
    weights = [common//t for t in scale]
    total = sum(weights)

    d = [[0]*q for _ in points]
    rem = [[0]*q for _ in points]
    lines = [[0]*q for _ in points]
    for (j,a,c), blocks in parts.items():
        if j == 0:
            for C in blocks:
                for i in C:
                    d[i][a] += len(C)-1
    for i,(x,y) in enumerate(points):
        for t,(u,v) in enumerate(points):
            if x == u or y == v:
                assert (i,t) not in used
                continue
            a = F.mul[F.sub(v,y)][F.inv[F.sub(u,x)]]
            lines[i][a] += 1
            if (i,t) not in used:
                rem[i][a] += 1
    for a0,fibre,w in reps:
        U = [[0]*q for _ in points]
        incidence = 0
        for (j,b,c),blocks in parts.items():
            if j != 1 or b not in fibre:
                continue
            for C in blocks:
                incidence += len(C)
                for i in C:
                    for t in C:
                        u = F.sub(points[i][0], points[t][0])
                        for v in fibre[b]:
                            U[i][F.mul[v][u]] += 1
        for i in range(n):
            for u in range(1,q):
                a = F.mul[a0][T[u]]
                assert U[i][u]+d[i][a]+rem[i][a] == lines[i][a]
                counts["partner equalities"] += 1
        energy, trace, norm = 0, 0, 0
        for e in V:
            z = [0]*n
            for (j,b,c),blocks in parts.items():
                if j != 1 or b not in fibre:
                    continue
                for C in blocks:
                    for i in C:
                        for t in C:
                            u = F.sub(points[i][0], points[t][0])
                            z[i] += w[e][F.mul[b][T[u]]] if u else h
            for i in range(n):
                vals = Counter()
                for u,v in enumerate(U[i]):
                    vals[F.dot[e][u]] += v
                assert all(vals[j] == vals[1] for j in range(1,p))
                assert z[i] == vals[0]-vals[1]
            mass = sum(z)
            trace += mass
            norm += sum(t*t for t in z)
            numerator = total*sum(a*t*t for a,t in zip(weights,z))
            numerator -= sum(a*t for a,t in zip(weights,z))**2
            assert 0 <= numerator <= 4*h*mass*common*total
            energy += numerator
            counts["centred inequalities"] += 1
        assert trace == q*h*incidence
        assert norm == q*sum(t*t for row in U for t in row)
        spatial = total*sum(a*sum(t*t for t in row) for a,row in zip(weights,U))
        spatial -= sum(sum(a*row[u] for a,row in zip(weights,U))**2 for u in V)
        assert energy == q*spatial
    counts["packings"] += 1


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    counts = Counter()
    for p,m in [(2,2),(2,3),(3,2),(2,4),(5,2),(3,3),(2,5),(7,2),(2,6),(3,4)]:
        F = Field(p,m)
        for r in range(1,m):
            data = characters(F,r,counts)
            counts["field and exponent pairs"] += 1
            if F.q <= 16:
                for mode in range(3):
                    check(F,r,data,mode,counts)
    for name,value in sorted(counts.items()):
        print(f"{name}: {value}")


if __name__ == "__main__":
    main()
