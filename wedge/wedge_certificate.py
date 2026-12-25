"""An odd parity certificate for the binary equations on a 6-flat.

Python 3.10+ standard library. All additions of bit vectors are XOR.
The verifier does not call the generator or a linear system solver.
"""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json


if not __debug__:
    raise RuntimeError("Run without -O so that the certificate is checked.")


def join(i, j):
    """Rows in six bits, then one wedge bit per coordinate pair."""
    x = i ^ j
    for bit, (a, b) in enumerate(combinations(range(6), 2), 6):
        x |= ((((i >> a) & (j >> b)) ^ ((i >> b) & (j >> a))) & 1) << bit
    return x


def partitions():
    ps = [[0]]
    for _ in range(3):
        ps = [p+[i] for p in ps for i in range(max(p)+2)]
    assert len(ps) == 15
    edges = list(combinations(range(4), 2))
    directions = (1, 2, 3, 4, 5, 6)
    indicators = [[p[i] == p[j] for i, j in edges] for p in ps]
    counts = [0]*15

    def extend(prefix):
        z = len(prefix)
        if z == 8:
            counts[prefix[0]] += 1
            return
        for option in range(15):
            if all((z ^ a) >= z or indicators[option][k] != indicators[prefix[z ^ a]][k]
                   for k, a in enumerate(directions)):
                extend(prefix+[option])
    extend([])
    for p, count in zip(ps, counts):
        assert count == (16 if len(set(p)) <= 2 else 0)
    return sum(counts)


def verify(records):
    """Check odd cardinality and even variable occurrences in the six-flat."""
    assert len(records) % 2 == 1
    variables = set()
    for i, j, z in records:
        assert all(type(u) is int for u in (i, j, z))
        assert 0 <= i < j < 64 and 0 <= z < 1 << 21
        w = z ^ join(i, j)
        variables ^= {(i, z), (j, z), (i, w), (j, w)}
    assert not variables


def span(generators):
    vals = {0}
    for x in generators:
        if x not in vals:
            vals |= {y ^ x for y in vals}
    return sorted(vals)


def delta(letter):
    i, a = letter
    return join(i, i ^ a)


def path(word, z=0):
    """Apply a word from left to right and return its formal sign."""
    result = set()
    for i, a in word:
        w = z ^ delta((i, a))
        result ^= {(i, z), (i, w)}
        z = w
    return z, result


@lru_cache(maxsize=None)
def substitution(left, right, bit):
    """Express one local word identity by original pair equations.

    The rows belong to an affine space of dimension at most three.
    Gaussian elimination is only used to construct the certificate.
    """
    base = left[0][0]
    rows = sorted(base ^ h for h in span([t for i, a in left+right for t in (a, i ^ base)]))
    states = span(join(i, j) for i, j in combinations(rows, 2))
    assert len(rows) <= 8 and len(states) <= 64
    columns = {(i, z): 1 << (1+a*len(states)+b) for a, i in enumerate(rows)
               for b, z in enumerate(states)}
    pivots = {}
    equations = []
    for i, j in combinations(rows, 2):
        u = join(i, j)
        for z in states:
            w = z ^ u
            if z > w:
                continue
            row = columns[i, z] ^ columns[i, w] ^ columns[j, z] ^ columns[j, w] ^ 1
            comb = 1 << len(equations)
            equations.append((i, j, z))
            while row:
                index = row.bit_length()
                if index not in pivots:
                    pivots[index] = (row, comb)
                    break
                x, y = pivots[index]
                row ^= x
                comb ^= y
            assert row != 1
    u, A = path(left)
    v, B = path(right)
    assert u == v
    row = bit
    for p in A ^ B:
        row ^= columns[p]
    comb = 0
    while row:
        x, y = pivots[row.bit_length()]
        row ^= x
        comb ^= y
    return tuple(eq for i, eq in enumerate(equations) if comb >> i & 1)


def generate():
    cert = set()
    a, b = 1, 2
    I = [0, 4, 8, 12]
    J = [0, 16, 32, 48]

    def use(word, pos, count, new, bit, start):
        old = tuple(word[pos:pos+count])
        z, _ = path(word[:pos], start)
        for i, j, u in substitution(old, tuple(new), bit):
            point = u ^ z
            cert.symmetric_difference_update([(i, j, min(point, point ^ join(i, j)))])
        word[pos:pos+count] = new

    start, offset = 0, 0
    for j in J:
        t = (j, b)
        start ^= delta(t)
        word = [letter for i in I for letter in (t, (i ^ offset, a), t)]
        for k, i in enumerate(I):
            u = i ^ offset
            use(word, 3*k, 3, [(j, a), (j ^ b, a), (u ^ b, a)],
                int(bool(i or j)), start)
        for pos in (0, 2):
            # A B C A B D  -> A A B C B D -> B C B D -> B B C D -> C D
            for k in (pos+2, pos+1):
                use(word, k, 2, [word[k+1], word[k]], 0, start)
            assert word[pos] == word[pos+1]
            del word[pos:pos+2]
            k = pos+1
            use(word, k, 2, [word[k+1], word[k]], 0, start)
            assert word[pos] == word[pos+1]
            del word[pos:pos+2]
        offset ^= b
        assert word == [(i ^ offset, a) for i in I]
    assert start == offset == 0
    verify(cert)
    return sorted(cert)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--make", action="store_true", help="generate the certificate")
    args = parser.parse_args()
    file = Path(__file__).with_name("wedge_certificate.json")
    print("four-row partition systems", partitions())
    if args.make:
        cert = generate()
        file.write_text(json.dumps(cert, separators=(",", ":"))+"\n", encoding="ascii")
    data = json.loads(file.read_text(encoding="ascii"))
    verify(data)
    print("paired equations", len(data), "rows", len({i for a,b,z in data for i in (a,b)}),
          "tags", len({x for a,b,z in data for x in (z, z ^ join(a,b))}))
