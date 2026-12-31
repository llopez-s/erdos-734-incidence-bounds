"""Finite controls for Sections 3 and 4 of Local pair counts and block multiplicities.

The small example below uses two copies of I in place of the large
interval array to test the subsequent calculations in isolation. Its
labels are arbitrary. It is not a solution of Erdős #734.
"""
from collections import Counter
from itertools import permutations, product
import random
import numpy as np


def signed(n):
    assert n in (5,7,11,13,17,19,23,29,31)
    squares={k*k%n for k in range(1,n)}
    Q=np.array([[0 if i==j else (1 if (i-j)%n in squares else -1)
                 for j in range(n)] for i in range(n)],dtype=np.int64)
    P=np.zeros_like(Q)
    P[:,0]=1
    assert np.array_equal(Q@Q.T,n*np.eye(n,dtype=np.int64)-1)
    U=2*np.hstack([Q+P,Q-P])
    assert np.array_equal(U@U.T,4*U.shape[1]*np.eye(n,dtype=np.int64))
    return U


def switch_test(n):
    """The conditioning map in the permutation matching argument."""
    images=Counter()
    for perm in permutations(range(n)):
        L=list(perm)
        keep=[(i,x) for i,x in enumerate(perm) if i>=2 and x>=2]
        for j in range(2):
            k=L.index(j)
            L[j],L[k]=L[k],L[j]
        assert all(L[i]==x for i,x in keep)
        assert L[:2]==[0,1]
        images[tuple(L)]+=1
    assert set(images.values())=={n*(n-1)}
    return sum(images.values())


def matrix(n):
    Q=signed(n)
    rng=np.random.default_rng(n+734)
    V=Q[:,rng.permutation(2*n)]*rng.choice([-1,1],(n,1))
    X=np.tile(np.eye(n,dtype=np.int64),(1,2))
    Y=np.column_stack([X+4+V,X+4-V,np.ones(n,dtype=np.int64)])
    assert Y.min()>=0 and Y.max()<=9
    D=2
    m=X.shape[1]
    H=2*(8*D+16*m)+1
    d=2*D+8*m+1
    assert np.array_equal(Y@Y.T,H+(d-1)*np.eye(n,dtype=np.int64))
    assert np.all(Y.sum(axis=1)==d)
    return Y,H,d


def verify_development(Y,H,d):
    cells,cols=Y.shape
    rng=random.Random(734)
    seeds=[[rng.sample(range(H),int(n)) for n in row] for row in Y.T]
    n=cells*H
    pair_counts=np.zeros((n,n),dtype=np.int32)
    degrees=np.zeros(n,dtype=np.int32)
    sizes=Counter()
    blocks=set()
    for seed in seeds:
        for i in range(H):
            block=tuple(sorted(x*H+(a+i)%H for x,S in enumerate(seed) for a in S))
            assert 2<=len(block)<n and block not in blocks
            blocks.add(block)
            sizes[len(block)]+=1
            pair_counts[np.ix_(block,block)]+=1
            degrees[list(block)]+=1
    assert len(blocks)==cols*H
    assert np.all(degrees==d) and np.all(pair_counts.diagonal()==d)
    np.fill_diagonal(pair_counts,0)
    assert pair_counts.sum()==n*(n-1)
    expected=H-(np.arange(n)[:,None]//H==np.arange(cells)[None,:])
    assert np.array_equal(pair_counts.reshape(n,cells,H).sum(axis=2),expected)
    for t in (2,3,4):
        for rem in (0,H//3,H-1):
            k=t*H+rem
            assert np.array_equal(pair_counts[:k,:t*H].reshape(k,t,H).sum(axis=2),expected[:k,:t])
            assert all(len([v for v in b if v<k])>=2 for b in blocks)
    print('toy points',n,'distinct developed blocks',len(blocks),
          'ordered pairs',n*(n-1),'degree',d,'peak lambda',pair_counts.max())


def shift_test():
    """Independent random group shifts and empirical occupancy in a toy case."""
    H=7
    groups=[(0,1,2),(1,3),(4,6)]
    total=Counter()
    for shift in product(range(H),repeat=len(groups)):
        data=Counter((y+a)%H for ys,a in zip(groups,shift) for y in ys)
        total.update(data[i] for i in range(H))
    expected=Counter({0:1})
    for ys in groups:
        new=Counter()
        for k,v in expected.items():
            new[k+1]+=v*len(ys)
            new[k]+=v*(H-len(ys))
        expected=new
    assert total==Counter({k:v*H for k,v in expected.items()})
    return sum(total.values())


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active")
    print('forced permutations',sum(switch_test(n) for n in range(3,9)))
    for n in (5,7,11,13,17,19,23,29,31):matrix(n)
    verify_development(*matrix(5))
    print('shift residues',shift_test())
