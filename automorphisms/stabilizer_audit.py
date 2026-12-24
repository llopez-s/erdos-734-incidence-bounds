"""Exact finite checks for the random stabilizer argument in automorphisms.tex.

Run with Python 3.10+ and the standard library only: python stabilizer_audit.py
No input files are read. Enumerate every labelled proper pairwise balanced
design on 3 through 7 points and check one representative per isomorphism
class. For each representative use its full automorphism group, all its
cyclic subgroups and all its setwise stabilizers of point subsets. Count a
subgroup once per representative, giving precedence to the full group and
then to cyclic subgroups. These are finite checks, not an asymptotic proof.

Points are singleton bit masks. Blocks and point subsets are masks. A group
element is a table giving its image on every mask. All bounds below use
integer arithmetic or exact fractions.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb


def labelled_designs(points):
    """Cover unordered pairs exactly once, branching on the first free pair."""
    pairs = {x | y for x, y in combinations(points, 2)}
    full = sum(points)
    inside = {
        block: {p for p in pairs if p & block == p}
        for block in range(1, full)
        if block.bit_count() >= 2
    }
    options = {p: [b for b in inside if p in inside[b]] for p in pairs}

    def extend(free, chosen):
        if not free:
            yield frozenset(chosen)
            return
        for block in options[min(free)]:
            if inside[block] <= free:
                yield from extend(free - inside[block], chosen + [block])

    yield from extend(pairs, [])


def action(images):
    """Extend a permutation of the points to all subsets."""
    table = [0]
    for x in images:
        table += [mask | x for mask in table]
    return tuple(table)


def representatives(designs, points):
    """Partition labelled designs into orbits under the full symmetric group."""
    symmetric = [action(p) for p in permutations(points)]
    todo = set(designs)
    assert len(todo) == len(designs)
    while todo:
        design = min(todo, key=sorted)
        copies = set()
        aut = []
        for g in symmetric:
            image = frozenset(g[b] for b in design)
            copies.add(image)
            if image == design:
                aut.append(g)
        assert copies <= todo and len(copies) * len(aut) == len(symmetric)
        todo -= copies
        yield design, aut


def test_groups(aut, identity):
    """Return distinct subgroups, retaining the first category of each."""
    groups = {frozenset(aut): "full"}
    for g in aut:
        powers = [identity]
        h = g
        while h != identity:
            powers.append(h)
            h = tuple(g[i] for i in h)
        groups.setdefault(frozenset(powers), "cyclic")
    for subset in range(1, len(identity) - 1):
        stabilizer = frozenset(g for g in aut if g[subset] == subset)
        groups.setdefault(stabilizer, "setwise")
    return groups


def orbits(objects, group):
    remaining = set(objects)
    result = []
    while remaining:
        x = min(remaining)
        orbit = {g[x] for g in group}
        assert orbit <= remaining
        result.append(orbit)
        remaining -= orbit
    return result


def check_incidence(design, inc, sizes, counts):
    """Check crossing pairs, exceptional degrees and the variance for every S."""
    n, b = len(inc), len(design)
    degree = {x: len(blocks) for x, blocks in inc.items()}
    total = sum(degree.values())
    assert b >= n and min(degree.values()) >= 2
    assert sum(k * k * m for k, m in sizes.items()) == n * (n - 1) + total
    for k in sizes:
        a = n - k
        assert k * a <= total and k * a - a * (a - 1) <= sizes[2]
        assert sum(sum(B.bit_count() == k for B in blocks) ** 2
                   for blocks in inc.values()) <= sizes[k] * (k + sizes[k] - 1)
    star = 1 + n / sum(Fraction(1, d - 1) for d in degree.values())
    assert star <= Fraction(total, n)
    assert sum((d - star) ** 2 / (d - 1) for d in degree.values()) <= b
    assert sum(d for d in degree.values() if d > 2 * star) <= 4 * b

    for S in range(1 << n):
        s = S.bit_count()
        # Multiply the centered incidence identity by n^2.
        variance = sum((n * (S & B).bit_count() - s * B.bit_count()) ** 2
                       for B in design)
        assert variance == sum((d - 1) * (n * bool(x & S) - s) ** 2
                               for x, d in degree.items())
        assert variance <= 2 * total * s * n + 4 * b * n * n
        counts["variance checks"] += 1


def check_fixed_points(inc, K, fixed, counts):
    """Bound fixed points using each moved point, including the pair blocks."""
    n, f = len(inc), fixed.bit_count()
    for x, blocks in inc.items():
        if x & fixed:
            continue
        assert sum((fixed & B).bit_count() >= 2 for B in blocks) <= 1
        assert f <= K + len(blocks)
        pairs = sum(B.bit_count() == 2 and bool(B & fixed) for B in blocks)
        assert pairs >= f - K - (n - f - 1)
        counts["moved points"] += 1


def check_triples(inc, group, large, threshold, max_orbit, fixed_masks, counts):
    """Compare direct orbit enumeration with the fixed-triple sum."""
    n = len(inc)
    K = max(map(int.bit_count, large))
    through = {x: blocks & large for x, blocks in inc.items()}
    triples = {(x, B, C) for x, blocks in through.items()
               for B in blocks for C in blocks}
    fixed_sum = len(triples)  # Identity element.
    direct = 0
    while triples:
        x, B, C = next(iter(triples))
        orbit = {(g[x], g[B], g[C]) for g in group}
        assert orbit <= triples
        triples -= orbit
        direct += 1
    lower = sum(len(set(map(int.bit_count, blocks))) ** 2
                for blocks in through.values())
    assert direct * max_orbit >= lower

    for g, fixed in fixed_masks.items():
        f = fixed.bit_count()
        invariant = {B for B in large if g[B] == B}
        moved = {B for B in invariant if 2 * (B & fixed).bit_count() <= B.bit_count()}
        other = invariant - moved
        # The moved parts are disjoint. The remaining blocks use distinct
        # fixed pairs, with at least floor(threshold / 2) + 1 fixed points.
        moved_parts = [B & ~fixed for B in moved]
        assert all(not (U & V) for U, V in combinations(moved_parts, 2))
        assert threshold * len(moved) <= 2 * (n - f)
        assert sum(comb((B & fixed).bit_count(), 2) for B in other) <= comb(f, 2)
        assert comb(threshold // 2 + 1, 2) * len(other) <= comb(f, 2)
        nf = sum(len(inc[x] & invariant) ** 2 for x in inc if x & fixed)
        assert nf <= len(invariant) * (len(invariant) - 1 + K)
        fixed_sum += nf
        counts["fixed block checks"] += 1
    assert fixed_sum == direct * len(group)
    counts["triple orbit checks"] += 1


def check_laws(inc, block_orbits, points, max_orbit, stabilizers, group,
               large, threshold, M, counts):
    """Test every nonempty trace window on each point orbit.

    For fixed stabilizer order h the block orbit length is m = |G| / h.
    With discrepancy |n*j - s*k| <= delta, the identity m*j = s*r puts
    k within delta/s of n*r/m. Each r permits at most 1 + floor(2*delta/s)
    integer sizes. Weight each retained block equally, including all orbits.
    """
    S, s, n = sum(points), len(points), len(inc)
    K = max(map(int.bit_count, large))
    stats = {}
    for orbit in block_orbits:
        B = next(iter(orbit))
        if B not in large:
            continue
        m, j, k = len(orbit), (S & B).bit_count(), B.bit_count()
        r = len(inc[next(iter(points))] & orbit)
        assert all(len(inc[x] & orbit) == r for x in points)
        assert all((S & C).bit_count() == j for C in orbit)
        assert m * j == s * r and m <= M
        assert all(m * len(stabilizers[C]) == len(group) for C in orbit)
        if j > 0:
            for C in orbit:
                stats[C] = (r, abs(n * j - s * k))
        counts["orbit incidences"] += 1

    for delta in {error for _, error in stats.values()}:
        kept = {B for B, (_, error) in stats.items() if error <= delta}
        law = Counter(len(stabilizers[B]) for B in kept)
        R = max(stats[B][0] for B in kept)
        for h, hits in law.items():
            m = len(group) // h
            allowed = {k for r in range(1, R + 1) for k in range(threshold, K + 1)
                       if abs(n * r * s - s * k * m) <= delta * m}
            actual = {B.bit_count() for B in kept if len(stabilizers[B]) == h}
            assert actual <= allowed
            assert len(allowed) <= R * (1 + (2 * delta) // s)
            assert hits <= M * len(allowed)
        # Compare subgroup membership counts with direct fixed-block counts.
        membership = Counter(g for B in kept for g in stabilizers[B])
        for g in group:
            assert membership[g] == sum(g[B] == B for B in kept)
        assert sum(h * hits for h, hits in law.items()) == sum(membership.values())
        counts["retained laws"] += 1
        counts["mixed orders"] += int(len(law) > 1)
        counts["mixed at largest"] += int(len(law) > 1 and s == max_orbit)
        counts["maximum order choices"] = max(counts["maximum order choices"], len(law))


def audit(design, aut, points, counts):
    identity = tuple(range(1 << len(points)))
    sizes = Counter(map(int.bit_count, design))
    inc = {x: {B for B in design if B & x} for x in points}
    check_incidence(design, inc, sizes, counts)
    for group, category in test_groups(aut, identity).items():
        counts[category] += 1
        point_orbits = orbits(points, group)
        block_orbits = orbits(design, group)
        max_orbit = max(map(len, point_orbits))
        stabilizers = {B: {g for g in group if g[B] == B} for B in design}
        fixed_masks = {g: sum(x for x in points if g[x] == x)
                       for g in group if g != identity}
        for fixed in fixed_masks.values():
            check_fixed_points(inc, max(sizes), fixed, counts)
        # Thresholds between occupied sizes give the same set of large blocks.
        for threshold in sorted(sizes):
            large = {B for B in design if B.bit_count() >= threshold}
            check_triples(inc, group, large, threshold, max_orbit, fixed_masks, counts)
            for orbit in point_orbits:
                check_laws(inc, block_orbits, orbit, max_orbit, stabilizers, group,
                           large, threshold, max(sizes.values()), counts)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O or -OO so all checks are enabled.")
    counts = Counter()
    expected = {3: (1, 1), 4: (5, 2), 5: (31, 4), 6: (352, 9), 7: (8389, 23)}
    print("n  labelled  classes")
    for n in range(3, 8):
        points = [1 << i for i in range(n)]
        designs = list(labelled_designs(points))
        classes = 0
        for design, aut in representatives(designs, points):
            audit(design, aut, points, counts)
            classes += 1
        print(f"{n}  {len(designs):8}  {classes:7}", flush=True)
        assert (len(designs), classes) == expected[n]
        counts["labelled designs"] += len(designs)
        counts["isomorphism classes"] += classes
    counts["design-subgroup pairs"] = sum(counts[k] for k in ("full", "cyclic", "setwise"))
    # Regression counts are checked after independent enumeration and tests.
    baseline = {
        "labelled designs": 8778, "isomorphism classes": 39,
        "design-subgroup pairs": 4443, "full": 39, "cyclic": 3851, "setwise": 553,
        "variance checks": 3688, "moved points": 224578, "fixed block checks": 57812,
        "triple orbit checks": 6344, "orbit incidences": 105822,
        "retained laws": 29894, "mixed orders": 13699, "mixed at largest": 6258,
        "maximum order choices": 3,
    }
    for key, value in baseline.items():
        print(f"{key}: {counts[key]}")
        assert counts[key] == value, (key, counts[key], value)
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
