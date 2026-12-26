"""Small independent checks for Frobenius maps and block-size multiplicities.

Python 3.10+ standard library. Run without -O. These are checks of
finite identities, not an extrapolation of the asymptotic bounds.
"""
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import json

POLY={2:3,4:7,8:11,16:19,32:37,64:67,128:131,256:285}


class Field:
    def __init__(self,q):
        self.q=q
        self.V=range(q)
        self.mul=[[self.product(x,y) for y in self.V] for x in self.V]
        self.inv=[0]+[self.mul[x].index(1) for x in range(1,q)]
        assert all(sorted(row)==list(self.V) for row in self.mul[1:])
    def product(self,x,y):
        a=0
        while y:
            if y&1:a^=x
            y>>=1
            x<<=1
            if x>=self.q:x^=POLY[self.q]
        return a
    def pow(self,x,e):
        if not e:return 0  # exponent 0 denotes the zero function
        if not x:return 0
        a=1
        for _ in range(e%(self.q-1)):
            a=self.mul[a][x]
        return a


def check(data):
    q,r=data["q"],data["r"]
    F=Field(q)
    n=2*q*r
    blocks=[list(range(2*q*j,2*q*(j+1))) for j in range(r)]
    c,z=data["c"],data["z"]
    assert len(c)==len(z)==3*q*r and set(c+z)<={"0","1"}
    for i in range(3*q):
        p,a,b=data["params"][i//q]
        for bit in "01":
            cells=[]
            for x in range(r):
                u=i*r+x
                if c[u]!=bit:continue
                h=F.product(i%q,F.pow(x,p))^F.product(b,F.pow(x,a))
                cells.append((x,2*h+int(z[u])))
            if len(cells)<2:continue
            for shift in range(2*q):
                blocks.append([2*q*x+(v^shift) for x,v in cells])
    taken=bytearray(n*n)
    for B in blocks:
        assert 1<len(B)<n and len(B)==len(set(B))
        for x,y in combinations(B,2):
            assert 0<=x<y<n and not taken[x*n+y]
            taken[x*n+y]=1
    assert sum(taken)==n*(n-1)//2
    hist=Counter(map(len,blocks))
    if "hist" in data:assert hist=={int(k):v for k,v in data["hist"].items()}
    assert data["cap"] is None or max(hist.values())<=2*q*data["cap"]
    return n,len(blocks),dict(sorted(hist.items()))


def check_signs(data):
    q,r=data['q'],data['r']
    field=Field(q)
    M=field.mul
    checked=0
    for x in range(r):
        for y in range(r):
            if x==y: continue
            h=x^y
            for b in range(q):
                c=0
                for layer,(p,s,a) in enumerate(data['params']):
                    assert p==1 and (a==0 or s==q//2)
                    i=b^M[a][field.pow(h,q//2-1)]
                    at=(layer*q+i)*r
                    c+=1 if data['c'][at+x]==data['c'][at+y] else -1
                assert c==1
                checked+=1
    return checked


def trace_example(m,extra=False):
    q=1<<m
    field=Field(q)
    M=field.mul
    gamma=2
    tr=[]
    for a in range(q):
        y=0
        for _ in range(m):y=M[y][y]^a
        assert y in (0,1)
        tr.append(y)
    C=tr.index(1)
    E=next(a for a in range(q) if not tr[a] and tr[M[a][M[gamma][gamma]]])
    c,z=[],[]
    for a in (0,1,gamma):
        for j in range(q):
            for x in range(q):
                v=M[x][M[j][j]]
                c.append(str(0 if a==gamma else tr[M[C][v]]^(int(extra and x%3==0))))
                z.append(str(tr[M[E][v]]))
    d=dict(q=q,r=q,cap=None,c="".join(c),z="".join(z),
           params=[(1,0,0),(1,q//2,1),(1,q//2,gamma)])
    n,b,hist=check(d)
    assert hist[q]>=2*q*q
    return n,b,check_signs(d)


def check_energy(m,r):
    q=1<<m
    sigma=1<<r
    tau=q//sigma
    k=1<<gcd(m,r)
    field=Field(q)
    M=field.mul
    inv=field.inv
    T=[field.pow(x,sigma-1) for x in range(q)]
    assert max(Counter(T).values())==k-1
    fr=[field.pow(x,sigma) for x in range(q)]
    back=[field.pow(x,tau) for x in range(q)]
    half=[field.pow(x,max(tau,sigma)//min(tau,sigma)) for x in range(q)]
    # Scaling the two coordinates carries d to d*T(a).
    # Run every d up to 32, then one per multiplicative coset.
    todo=set(range(1,q))
    energies=[]
    matches=0
    ordinary=0
    while todo:
        d=min(todo)
        todo.remove(d)
        if q>32:
            todo.difference_update(M[d][t] for t in T)
        relation=[(x,y) for x in range(q) for y in range(q) if T[x]^T[y]==d]
        counts=Counter()
        for x,y in relation:
            for z,w in relation:
                a,b=x^z,y^w
                counts[a,b]+=1
                if not a or not b:continue
                A,B=T[a],T[b]
                u,v=M[x][inv[a]],M[y][inv[b]]
                if u==v:continue
                def phi(U,V,P,Q,D):
                    R=P^Q^D
                    return (M[M[U][M[Q^D][U]^M[P][V]^R]][inv[M[P][U^V]]],
                            M[M[V][M[Q][U]^M[P^D][V]^R]][inv[M[Q][U^V]]])
                U,V=phi(u,v,A,B,d)
                assert U==fr[u] and V==fr[v]
                assert u==back[U] and v==back[V]
                if 3*r>m and 3*r<2*m and 2*r!=m:
                    R,S=phi(U,V,fr[A],fr[B],fr[d])
                    if sigma>tau:
                        assert (R,S)==(half[u],half[v])
                    else:
                        assert (u,v)==(half[R],half[S])
                matches+=1
        e=sum(x*x for x in counts.values())
        assert sum(counts.values())==len(relation)**2
        if q<=16:
            pairs=set(relation)
            assert e==sum((x^z^u,y^w^v) in pairs
                          for x,y in pairs for z,w in pairs for u,v in pairs)
        energies.append(e)
        ordinary=max([ordinary]+[count for (a,b),count in counts.items()
                                  if a and b and not(T[a]==T[b]==d)])
    return len(energies),max(energies),ordinary,matches


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    filename=Path(__file__).with_name("three_nets_witnesses.json")
    for d in json.loads(filename.read_text(encoding="utf-8")):
        print("design, sign equations",check(d),check_signs(d))
        for key in ("z","c"):
            neg=d.copy()
            found=False
            for i,val in enumerate(d[key]):
                neg[key]=d[key][:i]+str(1-int(val))+d[key][i+1:]
                try:check(neg)
                except AssertionError:
                    found=True
                    break
            assert found
    for m in range(2,6):
        for extra in (False,True):
            print("trace example, extra",extra,trace_example(m,extra))
    total=cases=0
    print("q r fixed-field order  tested-d  max-energy  max-ordinary-count  identities")
    for m in range(3,9):
        for r in range(2,m):
            n,e,b,count=check_energy(m,r)
            total+=count
            cases+=n
            print(1<<m,r,1<<gcd(m,r),n,e,b,count)
    print("relations",cases,"off-diagonal rational checks",total)


if __name__=="__main__":
    main()
