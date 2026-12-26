"""Directly check finite matrix examples for the note on local block counts.

Run under Python 3.10+ without -O. No third-party dependencies.
"""
from collections import Counter
from itertools import combinations


def multiplication(q):
    modulus = {2:3, 4:7, 8:11, 16:19, 32:37, 64:67}[q]

    def product(a,b):
        result=0
        while b:
            if b&1: result ^= a
            b >>= 1
            a <<= 1
            if a&q: a ^= modulus
        return result

    table = [[product(a,b) for b in range(q)] for a in range(q)]
    assert all(len(set(row)) == q for row in table[1:])
    return table


def example(q):
    V=range(q)
    M=multiplication(q)
    # A descending block of bits encodes all comparisons with one threshold.
    all_bits=(1<<q)-1
    test=[all_bits ^ ((1<<(u+1))-1) for u in V]
    rows = [int.from_bytes(b"".join(test[M[a][x]^b].to_bytes((q+7)//8,"little")
                                    for a in V for b in V),"little")
            for x in V]
    weight = q*q*(q-1)//2
    assert {row.bit_count() for row in rows} == {weight}
    assert q**3//2-weight == q*q//2
    overlap = q*(q-1)*(2*q-1)//6
    assert {(x&y).bit_count() for x,y in combinations(rows,2)} == {overlap}
    hist=Counter()
    for a in V:
        for b in V:
            vals=Counter(M[a][x]^b for x in V)
            size=0
            for t in V:
                if a: assert size==t
                hist[size]+=1
                size+=vals[t]
    assert sum(hist.values())==q**3 and sum(k*v for k,v in hist.items())==q*weight
    assert sum(k*(k-1)*v for k,v in hist.items())==q*(q-1)*overlap
    print(f"Q={q:2d} columns={q**3:6d} row sum={weight:6d} pair product={overlap:6d} "
          f"sizes={len(hist)}")


if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    for m in range(1,7): example(1<<m)
