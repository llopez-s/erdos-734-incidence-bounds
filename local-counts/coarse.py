"""Integer tests for Section 2 of Local pair counts and block multiplicities.

Requires NumPy. Use python -B coarse.py. For s=5 the levels are a small
boundary variant, for s=31 use the levels in the paper. These are tests of
the identities, not of asymptotic constants or the entire final family.
No character estimates are used to compute the tested entries.
"""
from functools import lru_cache
import numpy as np


class Tower:
    """K/F with s prime, elements coded by i+s*j in the basis (1,omega)."""
    def __init__(self,s):
        assert s in (5,31)
        self.s=s
        self.p=s*s
        self.V=np.arange(self.p,dtype=np.int64)
        self.Z=np.arange(s,dtype=np.int64)
        x,y=np.indices((s,s))
        self.A=(x+y)%s
        self.N=(-self.Z)%s
        self.P=x*y%s
        assert np.all(np.sort(self.P[1:],axis=1)==self.Z)
        rho=min(set(range(1,s))-set(self.P.diagonal()))
        x,y=np.indices((self.p,self.p))
        self.add=self.A[x%s,y%s]+s*self.A[x//s,y//s]
        self.neg=self.N[self.V%s]+s*self.N[self.V//s]
        self.sub=self.add[:,self.neg]
        self.mul=self.A[self.P[x%s,y%s],self.P[rho,self.P[x//s,y//s]]]+s*self.A[self.P[x%s,y//s],self.P[y%s,x//s]]
        assert np.all(np.sort(self.mul[1:],axis=1)==self.V)
        self.W=np.r_[1+s*self.Z,s]
        self.tr=self.P[2,self.V%s]
        self.L=self.tr[self.mul[self.W]]==0
        assert np.all(self.L.sum(axis=1)==s) and np.all(self.L[:,1:].sum(axis=0)==1)
        self.form=self.tr[self.mul[self.mul[self.W,self.W]]]
        self.ell=self.A[self.P[(self.W%s)[:,None],self.V//s], self.N[self.P[(self.W//s)[:,None],self.V%s]]]
        self.b=np.r_[self.P[self.P[self.Z,self.Z],self.Z],0]
        parts={}
        for i,row in enumerate(self.form):
            parts.setdefault(tuple(np.flatnonzero(row==0)),[]).append(i)
        assert set(map(len,parts.values()))=={2}
        self.packets=[list(group) for group in zip(*parts.values())]+[[]]
        self.bits=1<<np.arange(s+1,dtype=np.int64)
        self.lines=self.bits@self.L
        self.R=[]
        for active in self.packets:
            R=np.zeros((self.p,self.p),dtype=np.int64)
            for i in active:
                R+=self.bits[i]*(self.ell[i,:,None]==self.A[self.form[i],self.b[i]])
            self.R.append(R)


@lru_cache(None)
def tuples(share,s):
    # Greedy construction of lists of short ten-tuples, without common
    # entries in the same position. This implements the deletion step.
    rows=[]
    while True:
        @lru_cache(None)
        def search(i,left):
            if i==10:return () if left==0 else None
            if left<0 or left>(10-i)*(s//4)**2:return None
            for z in range(-(s//4),s//4+1):
                if z*z>left or any(y[i]==z for y in rows):continue
                ans=search(i+1,left-z*z)
                if ans is not None:return (z,)+ans
            return None
        row=search(0,share)
        if row is None:break
        rows.append(row)
    assert rows and all(sum(x*x for x in row)==share for row in rows)
    return rows


def perturb(n,s,a):
    h=n//20
    base,r=divmod(s*s,h)
    B=[]
    for i in range(h):
        opts=tuples(base+(i<r),s)
        for t in opts[(a+i)%len(opts)]:
            B.extend([t,-t])
    return np.array(B,dtype=np.int64)


def build(E):
    p,s=E.p,E.s
    rng=np.random.default_rng(734)
    d=8000*p*p
    arrays=[]
    for j,A in enumerate(E.packets):
        c=np.full(500 if j<2 else 1000,2,dtype=np.int64)
        if j==2:c[:2]=1
        m=next(row for row in E.ell if not any(np.array_equal(row==0,E.form[k]==0) for k in A))
        if s==5:
            M=np.full(p,6 if j<2 else 4,dtype=np.int64)
        else:
            codes=m
            M=np.arange((7*s+9)//10,8*s//10+1)[codes%(8*s//10-(7*s+9)//10+1)]
        B=np.stack([perturb(len(c),s,a) for a in range(p)])
        assert np.all(B@c==0) and np.all((B**2).sum(axis=1)==2*s*s)
        assert np.max(abs(B))<=s//4
        offsets=np.zeros_like(B)
        arrays.append((c,M,B,offsets))

    def degrees():
        t=np.zeros(p,dtype=np.int64)
        for A,(c,M,B,u) in zip(E.packets,arrays):
            R=sum((E.ell[i,:,None]==E.A[E.form[i],E.b[i]]).astype(np.int64) for i in A)
            t+=int(u.sum()*p+B.sum())+c.sum()*s*((2*M-1).sum()-2*(R.sum(axis=1) if A else 0))
        assert np.unique(t).size==1
        return int(t[0])

    c,M,B,u=arrays[-1]
    delta=d-degrees()
    assert 0<=delta<=4*p*u.size and delta%p==0
    q,r=divmod(delta//p,4)
    u.flat[:q]=4
    if r:u.flat[q]=r
    assert degrees()==d

    means=[]
    packed=[]
    maxf=0
    for j,(A,(c,M,B,u)) in enumerate(zip(E.packets,arrays)):
        Tbar=u*p+(s*(2*M[:,None]-1)-2*len(A))*c+B
        means.extend(Tbar.ravel().tolist())
        # integer coordinates c,B,u encode the whole length 500/1000 tuple
        vec=np.stack((c[None,:]+np.zeros_like(B),B,u),axis=2)
        gram=vec.swapaxes(1,2)@vec
        allbits=[]
        for a in range(p):
            kw=set(A)
            optional=list(set(range(s+1))-kw)
            rng.shuffle(optional)
            kw.update(optional[:M[a]-len(A)])
            assert len(kw)==M[a] and set(A)<=kw
            mask=sum(1<<int(i) for i in kw)
            allbits.append(mask)
            k=max(int(v).bit_count() for v in E.R[j][:,a])
            assert k<=4
            assert np.min(u[a]+c*(2*(M[a]-k)-s)+B[a])>=0
            maxf=max(maxf,int(np.max(u[a]+c*(2*M[a]-s)+B[a])))
        keep=np.bitwise_xor(np.array(allbits)[None,:],E.R[j])
        packed.append((keep,gram))
    g=sum(z*z for z in means)-d//p
    assert g>0 and g%p==0
    h=g//p
    assert p**2<=h<=324*500*p**2 and h%2==0
    assert min(means)>=p and max(means)<=9*p
    assert maxf<=10*s and sum(means)==d
    H=2*(h+8*d+16*2000*p*p)+1
    print('s',s,'p',p,'N',p*p,'D',d,'h',h,'H',H,'distinct coarse sums',len(set(means)),flush=True)
    return arrays,packed,h,d


def row_features(E,packed,x):
    z=E.sub[E.V[None,:],E.mul[x,:,None]]
    delta=(z==0).astype(np.int64)
    R=[]
    for keep,G in packed:
        hit=(keep[x,:,None]&E.lines[z])!=0
        R.append(np.stack((2*hit.astype(np.int64),delta,np.ones_like(z)),axis=-1))
        # At zero the number of selected directions replaces the Boolean hit.
        R[-1][E.V,E.mul[x],0]=[2*int(v).bit_count()-E.s for v in keep[x]]
    return np.stack(R,axis=0)


def verify(s):
    E=Tower(s)
    p=E.p
    arrays,packed,h,d=build(E)
    grams=np.stack([g for keep,g in packed],axis=0)
    rng=np.random.default_rng(2525)
    X=list(range(p)) if s==5 else [0,1,s,p-1]
    tests=0
    explicit=0
    if s==5:
        R=np.stack([row_features(E,packed,x) for x in X])
        left=R@grams
        for v in range(p):
            Z=left.reshape(p,-1)@R[:,:,:,E.sub[:,v],:].reshape(p,-1).T
            assert np.all(Z==h+d*(v==0)*np.eye(p,dtype=np.int64))
            tests+=p*p
    else:
        # Accumulate selected entries of XX^T directly, summing over the
        # three groups and every a,b. Contract the l index by its 3x3 Gram.
        pts=[(0,0),(0,1),(1,0),(s,1),(p-1,p-1)]
        for j,(x,z) in enumerate(pts):
            for y,w in pts[:j+1]:
                v=E.sub[z,w]
                ans=0
                for a0 in range(0,p,64):
                    a=slice(a0,min(p,a0+64))
                    def features(g,r,shift):
                        t=E.sub[E.sub[E.V,shift][None,:],E.mul[r,a,None]]
                        inds=packed[g][0][r,a]
                        L=2*((inds[:,None]&E.lines[t])!=0)
                        Z=t==0
                        L[Z]=[2*int(k).bit_count()-s for k in inds]
                        return np.stack((L,Z,np.ones_like(t)),axis=2)
                    for g in range(3):
                        U=features(g,x,0)
                        V=features(g,y,v)
                        ans+=int(np.sum((U@grams[g,a])*V))
                assert ans==h+d*(x==y and v==0),(x,y,v,ans)
                tests+=1
    for j,(c,M,B,u) in enumerate(arrays):
        # Compare explicit cell counts against packed features, including at z=ax.
        x=int(rng.integers(p))
        F=row_features(E,packed,x)[j]
        for a in [0,1,s,p-1]:
            keep=int(packed[j][0][x,a])
            U=[i for i in range(s+1) if keep>>i&1]
            z=E.sub[:,E.mul[a,x]]
            f=u[a]+2*E.L[U][:,z].sum(axis=0)[:,None]*c+(z==0)[:,None]*(B[a]-s*c)
            assert np.array_equal(f,F[a]@np.stack((c,B[a],u[a])))
            assert f.min()>=0 and f.max()<=10*s
            explicit+=f.size
        del F
    print('checked ordered triples',tests,'explicit multiplicities',explicit,flush=True)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active")
    verify(5)
    verify(31)
