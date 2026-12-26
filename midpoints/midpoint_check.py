"""Finite exclusions by midpoint moments, Python 3.10+ without -O.

Directions 0,...,p-1,p are represented by (1,s), (0,1).
All computations use only the standard library and integers.
"""
from collections import Counter, defaultdict
from itertools import product, combinations
from functools import lru_cache
from math import prod


def corr(p,S):
    return tuple(sum((x+i)%p in S for x in S) for i in range(1,(p+1)//2))

def families(p,T):
    # All local supplementary difference families centered in the first moment.
    @lru_cache(None)
    def single(size):
        return [(X, size*sum(X)%p, corr(p,X)) for X in combinations(range(p),size)]
    T=sorted(T, reverse=True)
    bysum=defaultdict(list)
    for X,u,c in single(T[0]):
        bysum[u].append((X,c))
    for other in product(*(single(t) for t in T[1:])):
        if any(T[j+1]==T[j+2] and other[j][0]>other[j+1][0] for j in range(len(other)-1)):
            continue
        a=(-sum(u for _,u,_ in other))%p
        for X,c in bysum[a]:
            if other and T[0]==T[1] and X>other[0][0]:
                continue
            counts=[sum(z) for z in zip(c,*(r[2] for r in other))]
            if min(counts)==max(counts):
                yield (X,)+tuple(w[0] for w in other)


def moments(p,f):
    M=Counter(((x+y)*((p+1)//2))%p for S in f for x in S for y in S)
    return tuple(sum(u**k*m for u,m in M.items())%p for k in range(p))

def prepare(p, typ):
    ans={}
    for j,t in typ.items():
        v={moments(p,f) for f in families(p,t)}
        assert v and all(w[0]==6 and w[1]==0 for w in v)
        ans[j]=v
    return ans

T13={'A':(3,6),'B':(4,4),'C':(3,3,1),'D':(4,1,1,1)}

@lru_cache(None)
def interpolation(p, base):
    # Slopes 0,...,p-1, infinity=p stand for (1,s),(0,1).
    def bracket(x,y):
        if x==y:
            return 0
        if x==p:
            return -1
        if y==p:
            return 1
        return y-x
    return tuple(tuple(prod(bracket(h,k) for k in base if k!=b)*
               pow(prod(bracket(b,k) for k in base if k!=b),-1,p)%p
               for b in base) for h in range(p+1))

def fits(p, opts, degree):
    # Interpolate on degree+1 directions with fewest remaining choices.
    base = tuple(sorted(range(p+1),key=lambda j:len(opts[j]))[:degree+1])
    mat = interpolation(p,base)
    extra = sorted((j for j in range(p+1) if j not in base),key=lambda j:len(opts[j]))
    check = [(j, opts[j], mat[j]) for j in extra]
    pows = [opts[i] for i in base]
    f = [0]*(p+1)
    for c in product(*pows):
        for j,allowed,row in check:
            u = sum(x*y for x,y in zip(c,row))%p
            if u not in allowed:
                break
            f[j] = u
        else:
            for j,u in zip(base,c):
                f[j] = u
            yield tuple(f)


def check5():
    p = 5
    big = list(families(p,(4,4,4)))
    small = list(families(p,(2,2)))
    assert (len(big), len(small)) == (7,5)
    def table(f):
        M = Counter(3*(x+y)%p for S in f for x in S for y in S)
        return tuple(M[j] for j in range(p))
    B, S = [list(map(table,fs)) for fs in (big,small)]
    dirs = [tuple((y-j*x)%p for j in range(p))+(-x%p,)
            for x in range(p) for y in range(p)]
    count = 0
    for vec in product(B,S,S,S,S,B):
        count += 1
        assert any(sum(m[h] for m,h in zip(vec,d))%p != 3 for d in dirs)
    assert count == 30625
    print('p=5, centered assignments rejected:', count)


def check13():
    p = 13
    lookup = prepare(p,T13)
    assert [len(v) for v in lookup.values()] == [156,106,676,1818]
    squares = {6*x*x%p for x in range(p)}
    assert all({m[2] for m in lookup[j]}==squares for j in 'AB')
    quadratics = {tuple((a+b*j+c*j*j)%p for j in range(p))+(c,)
                  for a,b,c in product(range(p),repeat=3)}
    filtered = {t for t in quadratics if sum(x in squares for x in t)>=12}
    rank_one = {tuple(6*(a+b*j)**2%p for j in range(p))+(6*b*b%p,)
                for a,b in product(range(p),repeat=2)}
    assert len(quadratics)==p**3 and filtered==rank_one
    print('p=13, quadratic vectors left:',len(filtered))

    # Keys in the nested dictionaries are moments 2,...,6.
    trie = {}
    lookup['AB'] = lookup['A'] | lookup['B']
    for label,rows in lookup.items():
        for m in sorted(rows):
            t = trie.setdefault(label,{})
            for u in m[2:7]:
                t = t.setdefault(u,{})
    def descend(cols,k):
        totals[k-1]+=1
        if k==7:
            return
        for line in fits(p,cols,k):
            descend(tuple(t[x] for t,x in zip(cols,line)),k+1)
    results = []
    for case,(C,D) in enumerate([(13,0),(13,0),(0,13),(0,1)]):
        labels = ['AB']*14
        labels[C],labels[D] = 'C','D'
        second = [6 if case and j!=p else 0 for j in range(14)]
        totals = Counter()
        descend(tuple(trie[j][u] for j,u in zip(labels,second)),3)
        results.append(tuple(totals[k] for k in range(3,7)))
    print('p=13, prefixes through degrees 3, 4, 5, 6:', results)
    assert results == [(52,52,52,0), (8788,180,0,0),
                       (28561,204,16,0), (19773,214,0,0)]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    check5()
    check13()
