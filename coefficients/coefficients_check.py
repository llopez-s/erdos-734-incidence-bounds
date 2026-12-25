"""Finite checks for 'Quadratic graphs with few coefficient pairs'.

Python 3.10+ and NumPy. Counting identities use integers. The last
routine is a numerical test of the sign and scaling of the Fourier
formula for the fourth moment of the kernel.
"""
from collections import Counter
from itertools import product, permutations, combinations
import random

import numpy as np


if not __debug__:
    raise RuntimeError("Run without -O so that checks are enabled.")


def quad(p, a, b, c, x):
    return x, (a*x*x+b*x+c) % p


def example(p, mode):
    rng = random.Random(73400+mode*100+p)
    F = range(p)
    X = set()
    for x in F:
        n = (p, p-1, p-1-(x % 2), 1+rng.randrange(p))[mode]
        X.update((x, y) for y in rng.sample(list(F), n))
    used = set()
    records = []

    def store(a, b, c, pts):
        for x, y in permutations(pts, 2):
            assert (x, y) not in used
            used.add((x, y))
        records.append(((a, b, c), tuple(pts)))

    if not mode:
        for b, c in product(F, repeat=2):
            store(1, b, c, [quad(p,1,b,c,x) for x in F])
    else:
        for _ in range(p*p):
            a, b, c = rng.choice(list(F)[:max(2, p//2)]), rng.randrange(p), rng.randrange(p)
            chosen = []
            for x in rng.sample(list(F),p):
                z = quad(p,a,b,c,x)
                if z in X and all((z,u) not in used for u in chosen):
                    chosen.append(z)
            if len(chosen) > 1:
                store(a,b,c,chosen)
        if mode in (1, 3):
            for z, w in combinations(sorted(X), 2):
                (x,Y),(y,Z) = z,w
                if x!=y and (z,w) not in used:
                    a = rng.randrange(p)
                    b = ((Z-Y)*pow(y-x,-1,p)-a*(x+y))%p
                    c = (Y-a*x*x-b*x)%p
                    store(a,b,c,[z,w])
    if mode!=2:
        assert len(used)==sum(x!=y for x,_ in X for y,_ in X)
    return X,records


def checks(p, mode):
    X, records = example(p, mode)
    F = range(p)
    P = list(product(F,repeat=2))
    cover = Counter()
    seen = set()
    direct = {t:Counter() for t in P}
    masses = Counter()
    rowcounts = Counter()
    inc = Counter()
    proj = Counter()
    # Coefficient counts use denominator p^3. Projected pair counts
    # at fixed (s,t) use p^2. The frequencies are encoded by x-y.
    for (a,b,c), Q in records:
        assert all(z in X and z==quad(p,a,b,c,z[0]) for z in Q)
        masses[a,b]+=len(Q)*(len(Q)-1)
        for z in Q:
            inc[a,z,b]+=len(Q)-1
        for z,w in permutations(Q,2):
            assert (z,w) not in seen
            seen.add((z,w))
            (x,Y),(y,Z)=z,w
            assert x!=y
            s,t = (x+y)%p, (Z-Y)*pow(y-x,-1,p)%p
            assert t==(a*s+b)%p
            cover[s,t]+=1
            rowcounts[a,b,s]+=1
            for A in F:
                d = (t-A*s)%p
                direct[A,d][(x-y)%p]+=1
                if A!=a:
                    # At fixed s' = d - (a-A)x the average over the
                    # first point is exactly a ridge on the second row.
                    proj[a,A,(d-(a-A)*x)%p]+=1
    assert sum(masses.values())==len(seen)
    assert max(masses.values(),default=0)<=p**3
    assert all(cover[s,t]==sum(rowcounts[a,(t-a*s)%p,s] for a in F)
               for s,t in P)
    assert all(cover[s,t]<=p**2 for s,t in P)
    for a,A in permutations(F,2):
        test = Counter()
        for (u,b,c), Q in records:
            if u==a:
                for x,Y in Q:
                    test[(b+(a-A)*x)%p]+=len(Q)-1
        assert all(test[s]==proj[a,A,s] for s in F)
    # Check every transported character at once as an equality
    # of coefficient lists in the cyclic group algebra.
    for A,d in P:
        trans = Counter()
        for (a,b,c),Q in records:
            rows = {x for x,Y in Q}
            if A==a:
                if d==b:
                    trans.update((x-y)%p for x in rows for y in rows)
                    trans[0]-=len(rows)
            else:
                s=(d-b)*pow(a-A,-1,p)%p
                for x in rows:
                    if 2*x%p!=s and (s-x)%p in rows:
                        trans[(2*x-s)%p]+=1
        assert trans==direct[A,d]
    # The identity on a rational graph, including a removed pole.
    for R in ({x:x*x%p for x in F},
              {x:pow(x+2,-1,p) for x in F if (x+2)%p},
              {x:(x**3+1)*pow(x-1,-1,p)%p for x in F if x!=1}):
        left = sum(sum(direct[a,b].values()) for a,b in R.items())
        same = sum(masses[a,b] for a,b in R.items())
        other = sum(rowcounts[A,B,(b-B)*pow(A-a,-1,p)%p]
                    for A,B in P for a,b in R.items() if A!=a)
        assert left==same+other
    # Exact line second moment for the actual weights and two other vectors.
    for v in [masses, Counter({P0:v for P0,v in masses.items() if v>=p**3/4}),
              Counter({(a,b): (a*b+2*b)%p-p//2 for a,b in P})]:
        line = [sum(v[a,(t-a*s)%p] for a in F) for s,t in P]
        assert sum(u**2 for u in line)==(p*sum(u*u for u in v.values())
                +sum(v.values())**2-sum(sum(v[a,b] for b in F)**2 for a in F))
    A=1
    D=np.zeros((p,p,p))
    for (x,Y),b in product(sorted(X),F):
        D[x,Y,b]=inc[A,(x,Y),b]/p - masses[A,b]/(p*len(X))
    errors = []
    for B,b in [(0,1),(p-1,0),(2,1)]:
        errors.append(chirp(D,A,B,b))
    return len(records),len(seen),max(errors)


def chirp(D,A,B,b):
    p=len(D)
    x=np.arange(p)
    total=0.
    for c in range(p):
        Y=(B*x*x+b*x+c)%p
        K=D[x[:,None],Y[:,None],(b+(B-A)*(x[:,None]+x))%p]
        total+=np.mean((K@K.T/p)**2)/p
    U=D[:,:,:,None]*D[:,:,None,:]
    Uhat=np.fft.fftn(U,axes=(1,2,3))/p**3
    k,h,j = np.indices((p,p,p))
    Z=np.zeros((p,p,p),complex)
    for t in x:
        phase=k*(B*t*t+b*t)+(h+j)*(B-A)*t
        Z+=Uhat[t]*np.exp(2j*np.pi*(phase%p)/p)/p
    error=abs(total-np.sum(abs(Z)**2))
    assert error < 1e-10
    return error


if __name__=="__main__":
    results=[checks(p,k) for p in (3,5,7,11,13) for k in range(4)]
    print("packings",len(results),"blocks",sum(t[0] for t in results),
          "ordered pairs",sum(t[1] for t in results))
    print("maximum floating point discrepancy",max(t[-1] for t in results))
