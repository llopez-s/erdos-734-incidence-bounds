"""Checks for Blocks contained in subdesigns. Python 3.10+ standard library.

The three tests use an affine completion, fragment selected planes into
near pencils or small blocks, then restrict and delete further incidences.
No inference about growing orders is based on these computations.
"""
from array import array
from collections import Counter, defaultdict
from itertools import combinations, product
from math import isqrt
from random import Random


def two(n):
    return n*(n-1)


def affine(t):
    F = range(t)
    v = t**4
    Q = t*t
    # Matrices as column pairs over F_t. In the extension u^2=d.
    d = next(k for k in F if k not in {x*x % t for x in F})
    points = list(product(F, repeat=4))
    ids = {x:i for i,x in enumerate(points)}
    planes = defaultdict(list)
    for i,(x,y,z,w) in enumerate(points):
        for h in F:
            planes[0,h,(x+h*z)%t,(y+h*w)%t].append(i)
        planes[0,t,z,w].append(i)
        for a,b in product(F, F):
            if b:
                planes[1,a,b,(z-a*x-d*b*y)%t,(w-a*y-b*x)%t].append(i)
    assert len(planes) == Q*(Q+1)
    assert all(len(p)==Q for p in planes.values())
    lines = []
    line_of = array('i', [-1]) * (v*v)
    for i,p in enumerate(points):
        for h in points[1:]:
            lead = next(j for j,u in enumerate(h) if u)
            if h[lead]!=1 or p[lead]:
                continue
            L = [ids[tuple((x+a*y)%t for x,y in zip(p,h))] for a in F]
            for i0,j0 in combinations(sorted(L),2):
                assert line_of[i0*v+j0] == -1
                line_of[i0*v+j0] = len(lines)
            lines.append(set(L))
    assert len(lines)*two(t) == two(v)
    by_plane = {}
    for key, block in planes.items():
        L = {line_of[x*v+y] for x,y in combinations(sorted(block),2)}
        assert len(L)*two(t) == two(Q)
        assert all(lines[i].issubset(block) for i in L)
        by_plane[key] = sorted(L)
        for i,j in combinations(sorted(block),2):
            a,b,c,e = (x-y for x,y in zip(points[i],points[j]))
            assert ((a*e-b*c)%t != 0) == bool(key[0])
    return planes, lines, by_plane


def moments(sizes, N, t, k):
    n = len(sizes)
    assert sum(sizes)*N == n*k*t
    assert sum((N*s-k*t)**2 for s in sizes)*(N-1) == n*t*k*(N-k)*(N-t)


def verify(t, planes, lines, by_plane, pieces, P, exact):
    Q = t*t
    seen = bytearray(Q**4)
    traces = defaultdict(list)
    for key,B in pieces:
        assert len(B)>=2 and B <= P and B <= set(planes[key])
        sizes = []
        for i in by_plane[key]:
            s = len(lines[i] & B)
            sizes.append(s)
            if s>=2:
                traces[i].append(s)
        moments(sizes,Q,t,len(B))
        for x,y in combinations(sorted(B),2):
            idx = x*Q*Q+y
            assert not seen[idx]
            seen[idx] = 1
        if exact and len(B)*8>7*Q:
            omissions = [t-s for s in sizes]
            if t>=16:
                assert 4*sum(d for d in omissions if 4*d<=t)>=sum(omissions)
    uncovered = two(len(P))-2*sum(seen)
    assert uncovered>=0 and (not exact or uncovered==0)
    moments([len(L & P) for L in lines],Q*Q,t,len(P))
    total_missing = number_two = fragmented = 0
    for i,L in enumerate(lines):
        p = len(L & P)
        a = traces[i]
        deficit = two(p)-sum(map(two,a))
        assert deficit >= 0
        total_missing += deficit
        number_two += a.count(2)
        assert sum(a)**2 <= t*(sum(a)+len(a)**2)
        if exact:
            if t not in a:
                fragmented += 1
                assert len(a)>=t
            if 4*max(a)>=3*t:
                assert 2*a.count(2) >= t*(t-max(a))
        for s in a:
            w = p-s
            assert max(0,s*w-deficit-len(a))**2 <= len(a)*w*w
    assert total_missing == uncovered
    b = Counter(len(B) for _,B in pieces)
    windows = Counter(isqrt(len(B)) for _,B in pieces)
    assert all(k<=max(b.values())*(2*j+1) for j,k in windows.items())
    print(t, len(P), len(pieces), sum(seen), uncovered, number_two, fragmented)


def test(t):
    rng = Random(734+t)
    Q = t*t
    allpoints = set(range(Q*Q))
    planes, lines, by_plane = affine(t)
    original = [(i,set(p)) for i,p in planes.items()]
    verify(t,planes,lines,by_plane,original,allpoints,True)
    modified = []
    for j,(i,B) in enumerate(original):
        if j%11:
            modified.append((i,B))
        elif j%33 == 0:
            modified.extend((i,lines[k]) for k in by_plane[i])
        else:
            keep = set(rng.sample(sorted(B),Q-1 if j%33==11 else Q//2))
            modified.append((i,keep))
            modified.extend((i,{x,y}) for x,y in combinations(sorted(B),2)
                            if x not in keep or y not in keep)
    verify(t,planes,lines,by_plane,modified,allpoints,True)
    P = set(rng.sample(sorted(allpoints),3*Q*Q//4))
    pieces = []
    for i,B in modified:
        A = {x for x in sorted(B & P) if rng.randrange(9)}
        if len(A)>=2:
            pieces.append((i,A))
    verify(t,planes,lines,by_plane,pieces,P,False)


def omission_test():
    # Test the elementary second-moment deduction at and beyond t=16.
    tests = 0
    for t in range(16,501):
        for i in range(126):  # delta=i/1000
            assert 4*(1000+t*i)*4 <= 3*1000*t
            tests += 1
        for d in range(t//4+1):
            assert 2*(d*(t-d)-two(d)) >= d*t
            tests += 1
    print("omission and crossing checks",tests)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    print("t points blocks pairs missing_ordered two_traces fragmented_if_full")
    for prime in (3,5,7):
        test(prime)
    omission_test()
