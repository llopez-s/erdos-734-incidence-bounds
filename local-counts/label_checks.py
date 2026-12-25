"""Local checks of the label counts in Section 5. Uses only Python 3.

The field tower has s=5. This is deliberately small. It cannot supply
all the distinct scalars for a complete family. Tests exercise the
individual cases, not the simultaneous bound at the limiting orders.
"""
from collections import Counter, defaultdict
from itertools import product

s=5
p=s*s
N=p*p


def add(a,b):
    return (a+b)%s+s*((a//s+b//s)%s)


def sub(a,b):
    return (a-b)%s+s*((a//s-b//s)%s)


def mul(a,b):
    x,y=a%s,a//s
    z,t=b%s,b//s
    return (x*z+2*y*t)%s+s*((x*t+y*z)%s)


K=range(p)
A=[[add(a,b) for b in K] for a in K]
S=[[sub(a,b) for b in K] for a in K]
M=[[mul(a,b) for b in K] for a in K]
assert all(sorted(row)==list(K) for row in M[1:])
rho=min(set(K)-{mul(x,x) for x in K})


def plus(a,b):
    return A[a%p][b%p]+p*A[a//p][b//p]


def diff(a,b):
    return S[a%p][b%p]+p*S[a//p][b//p]


def times(a,b):
    x,y=a%p,a//p
    z,t=b%p,b//p
    return A[M[x][z]][M[rho][M[y][t]]]+p*A[M[x][t]][M[y][z]]


def quad(P,Q,g):
    return plus(times(P,Q),times(g,plus(times(P,P),times(Q,Q))))


def cubic(t,g):
    return t+p*M[g][M[t][M[t][t]]]


def central(v,g):
    x,y=v%s,v//s
    return [cubic(u+s*((u*x+y+g*x*x)%s),g) for u in range(s)]


def digit_test():
    L=range(N)
    grouped=defaultdict(set)
    for a,b in product(L,repeat=2):
        grouped[a-b].add(diff(a,b))
    peak=max(map(len,grouped.values()))
    assert peak<=16
    print('digit pairs',N*N,'peak',peak)


def central_test():
    fixed_peak=var_peak=0
    count=0
    for g,h in product(range(1,s),repeat=2):
        first=[central(v,g) for v in K]
        second=[central(v,h) for v in K]
        var=Counter()
        for v,w in product(K,repeat=2):
            c=Counter(diff(a,b) for a,b in product(first[v],second[w])
                      if g!=h or v!=w or a!=b)
            if v==w:var.update(c)
            else:fixed_peak=max(fixed_peak,max(c.values()))
            count+=sum(c.values())
        var_peak=max(var_peak,max(var.values()))
    assert fixed_peak<=3 and var_peak<=6
    print('central comparisons',count,'fixed peak',fixed_peak,'varying peak',var_peak)


def mixed_test():
    # For each K-line here, the central input t ranges over ALL K.
    # This relaxes the restriction in the seed and upper bounds the count.
    peak=0
    count=0
    for r in K:
        for b in (0,1,7,23):
            for P in (0,1,p,N-1):
                for g,h in ((1,1),(1,2),(3,4)):
                    values=[quad(P,a+p*A[M[r][a]][b],g) for a in K]
                    counts=Counter(diff(cubic(t,h),value) for t,value in product(K,values))
                    peak=max(peak,max(counts.values()))
                    count+=sum(counts.values())
    assert peak<=6
    print('mixed comparisons',count,'peak',peak)


def ordinary_test():
    peak=0
    for g,h in product(range(1,s),repeat=2):
        for P,U in product((0,1,p,N-1),repeat=2):
            if P==U and g==h:continue
            c=Counter(diff(quad(P,q,g),quad(U,q,h)) for q in range(N))
            peak=max(peak,max(c.values()))
    assert peak<=2
    print('quadratic peak',peak)


if __name__=="__main__":
    digit_test()
    central_test()
    mixed_test()
    ordinary_test()
