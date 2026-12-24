"""Exact finite checks for block-tables.tex. Python 3.10+, standard library.

Run without -O. These tests are not a proof of the asymptotic bounds.
"""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def uniform(n):
    return [F(1, n)] * n


def tr(a):
    return list(zip(*a))


def dot(x, y):
    assert len(x) == len(y)
    return sum(a * b for a, b in zip(x, y))


def apply(a, x):
    return [dot(row, x) for row in a]


def rref(a, n):
    """Eliminate on the first n columns, returning pivot indices as well."""
    a = [list(map(F, row)) for row in a]
    pivots = []
    for c in range(n):
        k = len(pivots)
        p = next((i for i in range(k, len(a)) if a[i][c]), None)
        if p is None:
            continue
        a[k], a[p] = a[p], a[k]
        factor = a[k][c]
        a[k] = [z / factor for z in a[k]]
        for i, row in enumerate(a):
            if i != k and row[c]:
                a[i] = [u - row[c] * v for u, v in zip(row, a[k])]
        pivots.append(c)
    return a, pivots


def split(x, features):
    """A convex decomposition preserving the expected feature vector."""
    support = [i for i, w in enumerate(x) if w]
    A = [[1] * len(support)] + [list(row) for row in tr([features[i] for i in support])]
    T, pivots = rref(A, len(support))
    if len(pivots) == len(support):
        yield F(1), x
        return
    j = next(col for col in range(len(support)) if col not in pivots)
    v = [F(0)] * len(x)
    v[support[j]] = F(1)
    for k, pivot in enumerate(pivots):
        v[support[pivot]] = -T[k][j]
    lower = max(-a/b for a, b in zip(x, v) if b > 0)
    upper = min(-a/b for a, b in zip(x, v) if b < 0)
    for t, w in [(lower, upper/(upper-lower)), (upper, -lower/(upper-lower))]:
        for weight, y in split([a+t*b for a, b in zip(x, v)], features):
            yield weight*w, y


def cost(a, x, y, p):
    def err(z, values):
        return dot(z, [(v-p)**2 for v in values])
    return err(x, apply(a, y)) + err(y, apply(tr(a), x))


def verify_samples(D, A, R):
    n, m = len(D), len(D[0])
    x0, y0 = uniform(n), uniform(m)
    p = dot(x0, apply(D, y0))
    sigma = cost(D, x0, y0, p)
    error = sum((D[i][j]-A[i][j])**2 for i in range(n) for j in range(m))*F(1, n*m)
    assert len(rref(A, m)[1]) <= R
    rows = [list(a)+[b] for a, b in zip(A, apply(D, y0))]
    joint = [[F(0)]*m for _ in range(n)]
    mean_cost, total, count = 0, 0, 0
    best = None
    supports = set()
    for px, x in split(x0, rows):
        assert min(x) >= 0 and sum(x) == 1 and sum(map(bool, x)) <= R+2
        assert apply(tr(A), x) == apply(tr(A), x0)
        cols = [list(a)+[b] for a, b in zip(tr(A), apply(tr(D), x))]
        marginal = [F(0)]*m
        for py, y in split(y0, cols):
            assert min(y) >= 0 and sum(y) == 1 and sum(map(bool, y)) <= R+2
            assert apply(A, y) == apply(A, y0)
            assert dot(x, apply(D, y)) == p
            count += 1
            total += px*py
            supports.add(tuple(y))
            for j in range(m):
                marginal[j] += py*y[j]
                for i in range(n):
                    joint[i][j] += px*py*x[i]*y[j]
            loss = cost(D, x, y, p)
            mean_cost += px*py*loss
            best = min(best, loss) if best is not None else loss
        assert marginal == y0
    assert total == 1 and all(v == F(1, n*m) for row in joint for v in row)
    assert best <= mean_cost <= 3*sigma + 12*error
    return count, len(supports)


def game(A):
    """Primal value by enumerating active constraints at vertices."""
    m, n = len(A), len(A[0])
    eq = [1]*n + [0, 1]
    constraints = [list(r)+[-1, 0] for r in A]
    constraints += [[int(i == j) for j in range(n)]+[0, 0] for i in range(n)]
    optimum = None
    for basis in combinations(constraints, n):
        E, pivots = rref([eq, *basis], n+1)
        if len(pivots) != n+1:
            continue
        x = [r[-1] for r in E]
        y, w = x[:-1], x[-1]
        if min(y) < 0 or max(apply(A, y)) > w:
            continue
        if optimum is None or w < optimum[0]:
            optimum = (w, y)
    assert optimum is not None
    return optimum


def check_games():
    count = 0
    for m, n, upper in [(2, 3, 2), (3, 3, 1)]:
        for entries in product(range(upper+1), repeat=m*n):
            A = [entries[i*n:(i+1)*n] for i in range(m)]
            w, y = game(A)
            dual, x = game([[-z for z in row] for row in tr(A)])
            assert w == -dual
            assert w.denominator <= ((max(m, n)+1)*upper)**(max(m, n)+1)
            assert cost(A, x, y, w) == 0
            count += 1
    for k in (3, 5, 11, 17, 100):
        a = F(1, k)
        p = a*a
        assert cost([[0, 0], [0, 1]], [1-a, a], [1-a, a], p) == 2*a**3*(1-a)
        b = k**3
        matrix = [[b, 0], [0, 1]]
        w, col = game(matrix)
        assert w == F(b, b+1) and col[0] == F(1, b+1)
        assert w <= game([[0], [1]])[0] <= w/(1-F(1, b))
    return count


def check_saddles():
    """Solve box games by their vertices, with rational sqrt(z) upper bounds."""
    cases = reduced = 0
    for entries in product(range(3), repeat=4):
        A = [entries[:2], entries[2:]]
        u, v = [F(1, 3), F(2, 3)], [F(4, 5), F(1, 5)]
        p = dot(u, apply(A, v))
        z = cost(A, u, v, p)
        if z == 0:
            continue
        root = F(1)
        while root**2 < z:
            root *= 2
        while (root/2)**2 >= z:
            root /= 2
        lam = 4*root
        X = list(product(*[(F(0), b) for b in u]))
        Y = list(product(*[(F(0), b) for b in v]))
        H = [[e-p for e in row] for row in A]
        # The minimizer (x) chooses columns of this game.
        D = [[dot(x, apply(H, y))+lam*(sum(y)-sum(x)) for x in X] for y in Y]
        val, r = game(D)
        neg, c = game([[-z for z in row] for row in tr(D)])
        assert val == -neg
        x, y = apply(tr(X), r), apply(tr(Y), c)
        assert min(sum(x), sum(y)) >= F(1, 2)
        assert all(w <= lam for b, w in zip(x, apply(H, y)) if b)
        assert all(w >= -lam for b, w in zip(y, apply(tr(H), x)) if b)
        sub = [[a for a, yp in zip(row, y) if yp] for row, xp in zip(A, x) if xp]
        assert abs(game(sub)[0]-p) <= 8*root
        reduced += int(min(x+y) == 0)
        cases += 1
    # A family with a small row or column that has to be dropped.
    for sign in (-1, 1):
        a = F(1, 10**4)
        u = [1-a, a]
        A = [[1, 1], [1+sign, 1+sign]]
        if sign < 0:
            A = tr(A)
        p = 1+sign*a
        z = cost(A, u, u, p)
        assert 0 < 16*z < F(1, 100)
        H = [[e-p for e in row] for row in A]
        x, y = ([1-a, 0], u) if sign > 0 else (u, [1-a, 0])
        lam = F(1, 20)
        assert 16*z <= lam**2 <= 17*z*2
        assert all((val-lam)*(b-r) >= 0 for val, r, upper in zip(apply(H, y), x, u)
                   for b in (0, upper))
        assert all((val+lam)*(b-r) <= 0 for val, r, upper in zip(apply(tr(H), x), y, u)
                   for b in (0, upper))
        reduced += 1
        cases += 1
    return cases, reduced


def check_truncations():
    tested = 0
    for A in ([[1, 0], [0, 1000]], [[0, 1, 2], [1, 0, 0], [0, 1, 0]],
              [[2, 0, 1], [0, 200, 0], [1, 0, 10**6]],
              [[1, 0, 0], [0, 16, 0], [0, 0, 10**20]]):
        v, y = game(A)
        order = sorted(range(len(y)), key=lambda j: -y[j])
        m, T = max(len(y), len(A)), max(F(1), v)
        for t in (2, 5, 10, 100, 1000, 10**5, 10**10):
            # delta^beta = 1/t
            keep = [order[0]]
            for j in order[1:]:
                if y[j]*m*t**(3**(len(keep)-1)) < 1:
                    break
                keep.append(j)
            k = len(keep)
            tau = 1-sum(y[j] for j in keep)
            assert tau*t**(3**(k-1)) <= 1
            w, _ = game([[row[j] for j in keep] for row in A])
            assert v <= w <= v/(1-tau) <= m*T and w-v <= m*T*tau
            rhs = (m*T)**k * t**((3**(k-1)-1)//2)
            for i in range(2, k+2):
                rhs *= i
            assert w.denominator <= rhs
            tested += 1
    return tested


def margins(p, n, s, t, rng):
    """Check variance identities on a restricted affine plane."""
    points = rng.sample(list(product(range(p), repeat=2)), n)
    lines = [{i for i, (x, y) in enumerate(points) if (y-a*x-b) % p == 0}
             for a, b in product(range(p), repeat=2)]
    lines += [{i for i, (x, y) in enumerate(points) if x == a} for a in range(p)]
    blocks = [B for B in lines if len(B) >= 2]
    assert len(blocks) >= n
    assert all(sum(x in B and y in B for B in blocks) == 1 for x, y in combinations(range(n), 2))
    degrees = [sum(x in B for B in blocks) for x in range(n)]
    I = sum(degrees)
    assert sum(len(B)**2 for B in blocks) == n*(n-1)+I
    for a in (s, t):
        labels = [i % a for i in range(n)]
        rng.shuffle(labels)
        lhs = rhs = F(0)
        for i in range(a):
            X = {x for x in range(n) if labels[x] == i}
            lhs += sum((len(X & B)-F(len(X)*len(B), n))**2 for B in blocks)
            rhs += sum((degrees[x]-1)*(int(x in X)-F(len(X), n))**2 for x in range(n))
        assert lhs == rhs and lhs <= 2*I
    return len(blocks)


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    rng = Random(734)
    tests, pairs, supports = 0, 0, 0
    for r in (1, 2):
        for i in range(12):
            n, m = 5, 6
            U = [[rng.randrange(3) for _ in range(r)] for _ in range(n)]
            V = [[rng.randrange(3) for _ in range(r)] for _ in range(m)]
            A = [[dot(a, b) for b in V] for a in U]
            D = [row.copy() for row in A]
            for _ in range(i % 6):
                D[rng.randrange(n)][rng.randrange(m)] += (1 if i < 6 else 10**4)
            count, widths = verify_samples(D, A, r)
            tests, pairs, supports = tests+1, pairs+count, supports+widths
    print("sampled tables, outcomes, distinct column strategies per table summed:", tests, pairs, supports)
    print("matrix games with primal and dual certificates:", check_games())
    print("box games, cases losing a support index:", check_saddles())
    print("ordered-mass cutoffs:", check_truncations())
    print("blocks for the exact variance checks:",
          [margins(p, p*p-p//2, 2+p//4, 3+p//5, rng) for p in (3, 5, 7, 11, 13)])
    print("All checks passed.")


if __name__ == "__main__":
    main()
