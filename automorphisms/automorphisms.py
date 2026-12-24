"""Finite checks for automorphisms.tex, Python 3.10+ standard library.

These check identities, small groups and finite examples. They do not prove
asymptotic bounds, the classification or the stated external theorems.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, gcd, lcm, prod


def compose(p, q):
    return tuple(p[i] for i in q)


def inverse(p):
    u = [0]*len(p)
    for i, j in enumerate(p):
        u[j] = i
    return tuple(u)


def orbit(group, x, action):
    return frozenset(action(g, x) for g in group)


def all_orbits(group, points, action):
    todo = set(points)
    result = []
    while todo:
        O = orbit(group, next(iter(todo)), action)
        assert O <= todo
        todo -= O
        result.append(O)
    return result


def subgroups(group):
    # Enumerate by adjoining one element to a previously reached subgroup.
    # It suffices to try one generator per right coset.
    identity = tuple(range(len(next(iter(group)))))
    order = [identity] + sorted(group-{identity})
    ix = {g:i for i,g in enumerate(order)}
    mul = [[ix[compose(a,b)] for b in order] for a in order]
    inds = set(range(len(group)))
    queue = [(frozenset({0}), ())]
    seen = {queue[0][0]}
    for H, gens in queue:
        free = inds-H
        while free:
            x = min(free)
            free.difference_update(mul[h][x] for h in H)
            gen = gens + (x,)
            span = set(H)
            pending = list(H)
            for y in pending:
                for a in gen:
                    z = mul[y][a]
                    if z not in span:
                        span.add(z)
                        pending.append(z)
            new = frozenset(span)
            if new not in seen:
                seen.add(new)
                queue.append((new,gen))
    return [frozenset(order[i] for i in h) for h in seen]


def cycles(p):
    left = set(range(len(p)))
    sizes = []
    while left:
        i = min(left)
        j = i
        size = 0
        while j in left:
            left.remove(j)
            size += 1
            j = p[j]
        assert j == i
        sizes.append(size)
    return tuple(sorted(sizes))


def linear(p, d):
    V = list(product(range(p), repeat=d))
    ix = {v:i for i,v in enumerate(V)}
    group = set()
    for rows in product(V, repeat=d):
        a = tuple(ix[tuple(sum(x*y for x,y in zip(row,v)) % p for row in rows)]
                  for v in V)
        if len(set(a)) == len(V):
            group.add(a)
    assert len(group) == prod(p**d-p**i for i in range(d))
    return group


def affine(p):
    V = list(product(range(p), repeat=2))
    t = {tuple(((a+x)%p)*p + (b+y)%p for a,b in V) for x,y in V}
    g = {compose(s,u) for s in t for u in linear(p,2)}
    blocks = {frozenset(x*p+(m*x+b)%p for x in range(p))
              for m,b in V}
    blocks.update(frozenset(range(p*x,p*x+p)) for x in range(p))
    return g, blocks


def permute(g, B):
    return frozenset(g[x] for x in B)


def point(g, x):
    return g[x]


def triple(g, a):
    x, B, D = a
    return g[x], permute(g,B), permute(g,D)


def design(G, blocks, cut):
    n = len(next(iter(G)))
    assert Counter(pair for B in blocks for pair in combinations(sorted(B), 2)) == {
        pair:1 for pair in combinations(range(n),2)}
    assert all(permute(g,B) in blocks for g in G for B in blocks)
    large = {B for B in blocks if len(B) >= cut}
    degrees = [sum(x in B for B in blocks) for x in range(n)]
    star = 1+n/sum(Q(1,d-1) for d in degrees)
    w = [(d-star)/(d-1) for d in degrees]
    assert sum(w)==0
    energy = sum(sum(w[x] for x in B)**2 for B in blocks)
    assert energy == sum(w[x]*degrees[x] for x in range(n))
    assert energy == sum((d-star)**2/(d-1) for d in degrees) <= len(blocks)
    sizes = [sum(1 for _ in {len(B) for B in large if x in B}) for x in range(n)]
    point_orbits = all_orbits(G,range(n),point)
    for S in point_orbits:
        lhs = sum((len(S&B)*n-len(S)*len(B))**2 for B in blocks)
        assert lhs == sum((degrees[x]-1)*(n*int(x in S)-len(S))**2 for x in range(n))
        for O in all_orbits(G,large,permute):
            j = len(S&next(iter(O)))
            assert {len(S&B) for B in O} == {j}
            assert {sum(x in B for B in O)*len(S) for x in S} == {len(O)*j}
    trips = {(x,B,D) for x in range(n) for B in large if x in B
             for D in large if x in D}
    orbits = len(all_orbits(G,trips,triple))
    total = sum(sum(triple(g,T)==T for T in trips) for g in G)
    assert total == orbits*len(G)
    assert orbits*max(map(len,point_orbits)) >= sum(t*t for t in sizes)
    fixed = Counter()
    orders = Counter()
    for B in large:
        stab = {g for g in G if permute(g,B)==B}
        fixed.update(stab)
        orders[len(stab)] += 1
        assert len(stab)*len(orbit(G,B,permute)) == len(G)
    assert sum(fixed.values()) == sum(j*a for j,a in orders.items())
    for g in G:
        moved = {x for x in range(n) if g[x]!=x}
        if not moved:
            continue
        fixed_blocks = [B for B in large if permute(g,B)==B]
        assert len(fixed_blocks)==fixed[g]
        a = [B for B in fixed_blocks if 2*len(B&moved)>=len(B)]
        assert sum(len(B&moved) for B in a)<=len(moved)
        assert sum(len(B-moved)*(len(B-moved)-1) for B in fixed_blocks
                   if B not in a) <= (n-len(moved))*(n-len(moved)-1)
        for x in moved:
            assert sum(x in B and len(B-moved)>=2 for B in blocks)<=1
    return n,len(blocks),len(G),orbits,sorted(orders.items())


def subnormal():
    G = set(permutations(range(4)))
    chain = [G, {g for g in G if len(cycles(g))%2==0},
             {g for g in G if cycles(g) in ((1,1,1,1),(2,2))},
             {(0,1,2,3),(1,0,3,2)}, {(0,1,2,3)}]
    assert all(compose(compose(g,z),inverse(g)) in N
               for L,N in zip(chain,chain[1:]) for g in L for z in N)
    subs = subgroups(G)
    assert len(subs)==30
    nonsubnormal_failures = 0
    tests = 0
    for H in subs:
        for L,N in zip(chain,chain[1:]):
            ratio = len(H)//len(H&L)
            assert len(H) == ratio*len(H&L)
            assert (len(G)//len(L)) % ratio == 0
            cosets = {frozenset(compose(x,y) for y in N) for x in L}
            projected = {c for c in cosets if c&H}
            assert len(projected)*len(H&N)*ratio == len(H)
            assert len(cosets)%len(projected)==0
            tests += 1
        for L in subs:
            if (len(G)//len(L)) % (len(H)//len(H&L)):
                nonsubnormal_failures += 1
    assert nonsubnormal_failures
    return tests, nonsubnormal_failures


def torus_tests():
    checks = 0
    for q in (2,3,4,5,7,8,9,11):
        for j in range(1,13):
            for e in (1,-1):
                N = abs((e*q)**j - 1)
                exponent = sum((e*q)**k for k in range(j))
                assert N//gcd(N,exponent)==q-e
                checks += 1
    for n in range(1,9):
        hist = Counter()
        for perm in permutations(range(n)):
            parts = cycles(perm)
            hist[parts] += 1
            assert lcm(*parts)*prod(gcd(a,b) for a,b in combinations(parts,2)) >= prod(parts)
        for r in range(1,n+1):
            assert sum(cnt*t.count(r) for t,cnt in hist.items())*r==factorial(n)
            assert sum(cnt for t,cnt in hist.items() if max(t)<=r)*n <= r*factorial(n)
    return checks, sum(factorial(n) for n in range(1,9))


def isolation():
    # Test the survival formula on products of cyclic tori, without restricting
    # to the signs realized by any one family. Include small fields and j=2.
    checks = explicit = failures = small = 0
    for q in (2,3,4,5,7,8,9,11,13,16,19,23,27,29,31,32):
        for j in (2,3,5,7,11,13,17,19,23):
            for lengths in ((1,), (2,3), (3,4,5), (1,1,1,1), (2,2,6,9), (5,7,11),
                            (2,3,4,5,6), (9,10,11,12), (j,)):
                for signs in product((1,-1), repeat=len(lengths)+1):
                    a = q**j+signs[0]
                    factors = [q**k+e for k,e in zip(lengths,signs[1:])]
                    b = prod(factors)
                    dead = gcd(a,b)
                    if a<=1000 and q <= 5 and len(lengths)<=2:
                        assert sum(x*b % a == 0 for x in range(a))==dead
                        explicit += 1
                    if any(k%j==0 for k in lengths):
                        failures += dead>(q**2-1)**len(lengths)
                        continue
                    assert all((q**2-1)%gcd(a,m)==0 for m in factors)
                    assert dead <= (q**2-1)**len(lengths)
                    checks += 1
                    if j>=2*len(lengths)+3:
                        assert (q+1)*dead < a
                        small += 1
    assert min(failures,small,checks,explicit)>0
    return checks, small, explicit, failures


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Subnormal tests and failures for unrestricted L:", subnormal())
    print("Determinants and permutations:", torus_tests())
    print("Coprime tori, conditioning, direct enumeration, control failures:", isolation())
    for p,d,N in ((2,2,6),(3,2,55),(2,3,179)):
        gs = subgroups(linear(p,d))
        print("GL",d,p,len(gs),sorted({len(H) for H in gs}))
        assert len(gs)==N
    g,blocks = affine(3)
    print("Plane",design(g,blocks,3))
    for removed in ({0},{0,1}):
        pts = sorted(set(range(9))-removed)
        trs = {tuple(pts.index(h[i]) for i in pts) for h in g if permute(h,removed)==removed}
        bs = {frozenset(pts.index(x) for x in B-removed) for B in blocks if len(B-removed)>=2}
        print("Restriction",design(trs,bs,2))
    star = {frozenset(range(5))} | {frozenset((i,5)) for i in range(5)}
    print("Near pencil",design({z+(5,) for z in permutations(range(5))},star,2))
    print("All checks passed.")


if __name__=="__main__":
    main()
