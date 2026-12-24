"""Exact finite checks for Dense restrictions of point-transitive designs.

Python >= 3.10, standard library. Run without -O. Finite tests only.
"""
from collections import Counter
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("run without -O")


def affine(q):
    """AG(2,q), prime q, using point indices q*x+y and bit sets."""
    lines = [sum(1 << (q*x + (a*x + b) % q) for x in range(q))
             for a in range(q) for b in range(q)]
    return lines + [((1 << q) - 1) << (q*x) for x in range(q)]


def translate(z, h, q, layers):
    u, a, b = h
    c, j = divmod(z, q*q)
    x, y = divmod(j, q)
    return (((c+u) % layers) * q + (x+a) % q)*q + (y+b) % q


def restrict(layers):
    # Disjoint affine planes, with all cross-plane pairs as size-two
    # blocks. Keep just the plane lines to test the Gram identities.
    # This is a finite packing test and does not implement asymptotic
    # lower cutoffs on the kept sizes.
    q = 3
    s, v = q*q, layers*q*q
    lines = [line << (c*s) for c in range(layers) for line in affine(q)]
    pairs = [2**i + 2**j for i, j in combinations(range(v), 2)
             if i//s != j//s]
    r = q + 1
    assert {sum((b >> i) & 1 for b in lines) for i in range(v)} == {r}
    for i, j in combinations(range(v), 2):
        test = (1 << i) | (1 << j)
        assert sum(b & test == test for b in lines + pairs) == 1
    G = list(product(range(layers), range(q), range(q)))
    perms = {h: [1 << translate(z, h, q, layers) for z in range(v)] for h in G}
    def move(U, h):
        return sum(t for z, t in enumerate(perms[h]) if (U >> z) & 1)
    assert all({move(b, h) for b in lines} == set(lines) for h in G)
    def norm(u):
        # ||V^t u||^2 = (sum u)^2 + (r-1)||u||^2 - u^t A u.
        total = sum(u)
        actual = sum(sum(t for i, t in enumerate(u) if (b >> i) & 1)**2 for b in lines)
        missed = 2*sum(u[i]*u[j] for i, j in combinations(range(v), 2)
                       if i//s != j//s)
        assert actual == total**2 + (r-1)*sum(t*t for t in u) - missed
        return actual

    n = 0
    cases = Counter()
    seen = set()
    for X in range(1, 1 << s):
        if X.bit_count() < 3 or any(X & b == X for b in lines):
            continue
        n += 1
        if X in seen:
            continue
        size = X.bit_count()
        translates = {move(X, h) for h in G}
        seen.update(translates)
        # Overlap threshold rho^2*v/2 with rho=|X|/v.
        cc = {X}
        work = [X]
        while work:
            u = work.pop()
            for w in translates - cc:
                if 2*v*(u & w).bit_count() >= size**2:
                    cc.add(w)
                    work.append(w)
        # For this abelian action the component stabilizer is the kernel.
        H = {h for h in G if move(X, h) in cc}
        assert len(H)*len(translates) == v*len(cc)
        cases[v//len(H)] += 1
        orbits = {sum({1 << translate(z, h, q, layers) for h in H})
                  for z in range(v)}
        Y = max(orbits, key=lambda U: (U & X).bit_count())
        sy = Y.bit_count()
        assert v % sy == 0 and v*(X & Y).bit_count() >= sy*size
        freq = Counter((b & Y).bit_count() for b in lines)
        assert all(j*f % sy == 0 for j, f in freq.items())
        # Gram on the difference of the two scaled indicators.
        diff = [sy*((X >> i) & 1) - size*((Y >> i) & 1) for i in range(v)]
        assert norm(diff) == sum((sy*(b & X).bit_count() -
                                  size*(b & Y).bit_count())**2 for b in lines)
        # Variance of the orbit average, with denominators cleared.
        sums = [sum((u >> i) & 1 for u in cc) for i in range(v)]
        assert all(t*sy == len(cc)*(X & Y).bit_count()
                   for i, t in enumerate(sums) if (Y >> i) & 1)
        vals = [[(u >> i) & 1 for i in range(v)] for u in cc]
        lhs = sum(norm([len(cc)*a-b for a, b in zip(row, sums)]) for row in vals)
        assert lhs == len(cc)**2*sum(norm(row) for row in vals) - len(cc)*norm(sums)
    print(f"layers={layers}: {n} proper subsets in first plane, "
          f"translation classes by index {dict(cases)}")


def variance(q, a, b):
    # Bernoulli deletions of probability a/b. Compare the law by exhaustive
    # enumeration with the covariance formula, using only integers.
    lines = affine(q)
    v, t = q*q, len(lines)
    z = b**v
    counts, second = [0]*(q+1), [0]*(q+1)
    for X in range(1 << v):
        m = X.bit_count()
        wt = a**m * (b-a)**(v-m)
        for j, c in Counter((X & L).bit_count() for L in lines).items():
            counts[j] += c*wt
            second[j] += c*c*wt
    beta = [comb(q-1, j)*a**j*(b-a)**(q-1-j) for j in range(q)] + [0]
    crossing = sum(bool(x & y) for x in lines for y in lines if x != y)
    for j in range(q+1):
        m = comb(q, j)*a**j*(b-a)**(q-j)*b**(v-q)
        assert counts[j] == t*m
        cov = a*(b-a)*(beta[j]-beta[j-1])**2 * b**(2*v-2*q)
        assert second[j]*z-counts[j]**2 == t*m*(z-m) + crossing*cov
    print(f"AG(2,{q}): {1<<v} subsets, all variances at {a}/{b} agree")


def assignments(p):
    # Every unordered family of at most two nonempty disjoint sets.
    for a in product(range(3), repeat=p):
        A = [i for i in range(p) if a[i] == 1]
        B = [i for i in range(p) if a[i] == 2]
        if A and (not B or A[0] < B[0]):
            yield [A, B] if B else [A]


def moments(p):
    # Use monic H=1, all z+c, and z^2+z+c. Vary N from 0 through
    # p-2. Test the first nonzero antidiagonal without a basis change.
    weights = [(1,)] + [(c, 1) for c in range(p)] + [(c, 1, 1) for c in range(p)]
    h2 = (p+1)//2
    checks = escapes = trivial = 0
    for sets in assignments(p):
        for H in weights:
            pairs = [(u, w, sum(c*pow((u+w)*h2, i, p)
                                for i, c in enumerate(H)) % p)
                     for A in sets for u in A for w in A]
            K = len(sets)*len(H)
            checks += 1
            for d in range(p-1):
                T = [sum(pow(u, a, p)*pow(w, d-a, p)*h for u, w, h in pairs) % p
                     for a in range(d+1)]
                L = [sum(pow(w-u, k, p)*pow(w+u, d-k, p)*h for u, w, h in pairs) % p
                     for k in range(min(K-1, d)+1)]
                if any(T):
                    assert sum(t != 0 for t in T) <= K
                    assert any(L)
                    escapes += int(not L[0])
                    break
                assert not any(L)
            else:
                trivial += 1
    assert trivial > 0
    # For p=3, d<=1. The sole extra test (k=1) is antisymmetric.
    assert (escapes == 0) if p == 3 else (escapes > 0)
    print(f"p={p}: {checks} weighted families, {escapes} need k>0, "
          f"{trivial} zero through degree {p-2}")


def pencils(p):
    # Conic YZ=X^2. List affine points followed by the points at infinity.
    points = [(x,y,1) for x,y in product(range(p), repeat=2)] + [
        (x,1,0) for x in range(p)] + [(1,0,0)]
    C = [P for P in points if (P[1]*P[2]-P[0]**2) % p == 0]
    def incident(P,L):
        return (P[0]*L[0]+P[1]*L[1]+P[2]*L[2]) % p == 0
    n = {L:sum(incident(P,L) for P in C) for L in points}
    assert max(n.values()) == 2
    assert list(n.values()).count(0) == p*(p-1)//2
    for P in points:
        counts = Counter(k for L,k in n.items() if incident(P,L))
        if P in C:
            assert counts[0] == 0 and counts[1] == 1
        else:
            assert counts[1] in (0, 2)
            assert counts[0] == counts[2] == (p+1-counts[1])//2
    print(f"PG(2,{p}): {len(points)} conic pencils, {p*(p-1)//2} external lines")


def divisors():
    for p in (2,3,5,7,23,97):
        for a in range(1,101):
            v = p**a
            # Bound the square of T+q*sum(1/d) from both sides with
            # max(T^2, (sum(v/d))^2/v), up to a factor of four.
            ds = [p**i for i in range(a+1)]
            prefix = 0
            bounds = []
            for T in reversed(ds):
                bounds.append(max(T*T*v, prefix**2))
                prefix += v//T
            delta = min(a % 4, (-a) % 4)
            goal = p**((a-delta)//2)
            assert goal*v <= min(bounds) <= 4*goal*v
            assert bounds[a-a//4] <= 4*goal*v
    print("600 prime powers: geometric bounds agree")


if __name__ == "__main__":
    for layers in (1, 2, 3):
        restrict(layers)
    for q in (2, 3):
        for a, b in ((1, 2), (1, 10), (4, 5)):
            variance(q, a, b)
    for p in (3, 5, 7):
        moments(p)
    for p in (3, 5, 7, 11, 17, 31):
        pencils(p)
    divisors()
