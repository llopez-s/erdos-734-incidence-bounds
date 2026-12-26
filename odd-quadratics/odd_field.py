"""Small fields for the exact tests. Elements of F9 are a+bi encoded as a+3*b."""
from itertools import product


class Field:
    def __init__(self, q):
        self.q = q
        self.p = p = 3 if q == 9 else q
        assert p >= 3 and all(p % t for t in range(2, p))
        self.K = K = range(q)

        def add(a, b):
            return (a % p + b % p) % p + p * ((a // p + b // p) % p)

        def mul(a, b):
            y, x = divmod(a, p)
            v, u = divmod(b, p)
            return (x*u - y*v) % p + p * ((x*v + y*u) % p)

        self.a = [[add(x, y) for y in K] for x in K]
        self.m = [[mul(x, y) for y in K] for x in K]
        self.neg = [next(y for y in K if add(x, y) == 0) for x in K]
        self.sub = [[add(x, self.neg[y]) for y in K] for x in K]
        self.inv = [None] + [next(y for y in K if mul(x, y) == 1) for x in K[1:]]
        self.sq = [mul(x, x) for x in K]
        self.chi = [0] + [1 if x in self.sq else -1 for x in K[1:]]
        self.U = list(product(K, repeat=2))
        self.V = list(product(K, repeat=3))
        self.args = [(x, 1) for x in K] + [(1, 0)]
        # Exponent of a nontrivial additive character, trivial on F3 inside F9.
        self.ex = [x // p if q == 9 else x for x in K]

    def form(self, P, u):
        # Polynomial coefficients A, B, C of Ax^2+Bxy+Cy^2.
        a, b, c = P
        x, y = u
        m, z, s = self.m, self.a, self.sq
        return z[z[m[a][s[x]]][m[b][m[x][y]]]][m[c][s[y]]]

    def dot(self, u, v):
        return self.a[self.m[u[0]][v[0]]][self.m[u[1]][v[1]]]

    def det(self, u, v):
        return self.sub[self.m[u[0]][v[1]]][self.m[u[1]][v[0]]]

    def scale(self, s, u):
        return tuple(self.m[s][x] for x in u)

    def add(self, u, v):
        return tuple(self.a[x][y] for x, y in zip(u, v))

    def normal(self, v):
        return self.scale(self.inv[next(x for x in v if x)], v)

    def disc(self, P):
        a, b, c = P
        return self.sub[self.sq[b]][self.m[4 % self.p][self.m[a][c]]]
