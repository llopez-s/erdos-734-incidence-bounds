"""Heuristic search for an integer cube certificate via linear programming.

Run with NumPy and SciPy. This optional program illustrates the discovery
process, not the proof. A solver may select a different optimal face.
The independent exhaustive test of the chosen table is cube_check.py.
The order of rows is AB, AC, BA, BC, CA, CB. Columns use lexicographic
order for the outside letters (equal end, mixed end). The remaining six
coordinates describe an all-C rectangle with unordered outside letters.
"""
from collections import Counter
from itertools import product, permutations
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

COL = range(3)
V = list(product(COL, repeat=3))
ED = ((0, 1), (0, 2), (1, 2))
BIT = {(i,j):1<<ED.index(tuple(sorted((i,j)))) for i, j in permutations(COL, 2)}
ORD = list(permutations(COL))


def edge(a, b, i, j):
    return a[i]==a[j]==b[i]==b[j]==2 or sorted(Counter((a[i], a[j], b[i], b[j])).values()) == [1, 3]


def legal():
    N = [{a:[b for b in V if edge(a,b,i,j)] for a in V} for i,j in ED]
    both = {(a,b,r,s):set(N[r][a]) & set(N[s][b])
            for a,b in product(V, repeat=2) for r,s in ((1,0),(2,0),(2,1))}
    for a in V:
        if tuple(sorted(a)) != a:
            continue
        for b,c,d in product(N[0][a], N[1][a], N[2][a]):
            if any(tuple(sorted(x)) < a for x in (b,c,d)):
                continue
            for e in both[b,c,1,0]:
                if tuple(sorted(e)) < a:
                    continue
                for f in both[b,d,2,0]:
                    if tuple(sorted(f)) < a:
                        continue
                    for g in both[c,d,2,1]:
                        if tuple(sorted(g)) < a:
                            continue
                        for h in both[e,f,2,1]:
                            if tuple(sorted(h)) >= a and h in N[0][g]:
                                yield a,b,c,e,d,f,g,h


def representatives():
    for cube in legal():
        def minimal():
            for i,j,k in ORD:
                bits = (BIT[i,j], BIT[i,k], BIT[j,k])
                perm = [sum(b for r,b in enumerate(bits) if t>>r & 1) for t in range(8)]
                for t in range(8):
                    if cube[0] != (cube[t][i],cube[t][j],cube[t][k]):
                        continue
                    other = tuple((cube[h^t][i],cube[h^t][j],cube[h^t][k]) for h in perm)
                    if other < cube:
                        return False
            return True
        if minimal():
            yield cube



def compressed():
    vectors = set()
    for cube in representatives():
        v=[0]*60
        for t in range(8):
            for d, (i,j) in enumerate(ED):
                if t>>d&1: continue
                a,b=cube[t],cube[t^(1<<d)]
                if a[i]!=a[j]:
                    a,b=b,a
                x=a[i];y=b[j] if b[i]==x else b[i]
                k=3-i-j
                c,e=a[k],b[k]
                if x==y:
                    assert y==2
                    idx=54+max(c,e)*(max(c,e)+1)//2+min(c,e)
                else:
                    idx=9*(2*x+y-int(y>x))+3*c+e
                v[idx]+=1
        vectors.add(tuple(v))
    return np.array(sorted(vectors))


def predicted(a,b,t):
    # Formal edge frequencies: used as a linear extension even for
    # parameter choices that do not yield a probability vector.
    # t = Pr[major 0, minor 1]. Each maj has prob 2*p_i^2 on a noncollapsed edge.
    c=1-a-b
    p=np.array([a,b,c])
    beta=np.outer(p,p)
    v01=t
    v02=2*a*a-t
    v10=4*a*b-t
    v12=2*b*b-v10
    v20=4*a*c-v02
    v21=4*b*c-v12
    v22=1-4*(a*b+b*c+a*c)
    # P(edge all 2) = 2*P(equal pair of 2) - P(major 2 differing)
    assert abs(v22-(c*c-.5*(v20+v21)))<1e-8
    return np.r_[np.kron([v01,v02,v10,v12,v20,v21],beta.ravel()),v22*np.array([a*a,2*a*b,b*b,2*a*c,2*b*c,c*c])]



from fractions import Fraction
from math import lcm
def printz(z):
    ints=[Fraction(float(x)).limit_denominator(10000) for x in z]
    l=lcm(*(x.denominator for x in ints))
    zz=np.array([int(l*x) for x in ints],dtype=object)
    print("scale",l,"min",min(M@zz),"l1",sum(abs(zz)),flush=True)
    print(zz[:54].reshape(6,9),zz[54:],flush=True)

def find(dmax):
    # Enforce insensitivity to the residual parameter t and zero
    # expectation for two equal parts. Search for a negative expectation
    # at selected nearby profiles, with the scale d*c factored out.
    eq=[]
    dirs=[.003,.015,.03,.05,.08,.105,.15,.2,.24,.28,.30,.32,.34,.36,.38,.40,.45,.5]
    for a,b in [(1,0),(0,1),(0,0),(.5,.5),(.5,0),(0,.5)]:
        eq.append(predicted(a,b,1)-predicted(a,b,0))
    eq.append(predicted(.5,.5,0))
    eq=np.array(eq)
    other=[]
    for d in dirs:
        if d>dmax:continue
        for e in [0,1,2]:
            c=d*d/(1+np.sqrt(1-(3-e)*d*d))
            a=(1+d-c)/2;b=1-a-c
            other.append(predicted(a,b,0)/(d*c))
    other=np.array(other)
    mat=np.r_[M,-other]
    b=np.r_[np.zeros(len(M)), -np.ones(len(other))]
    A=sparse.csr_matrix(np.c_[-mat,mat])
    res=linprog(np.ones(120),A_ub=A,b_ub=b,A_eq=np.c_[eq,-eq],b_eq=np.zeros(len(eq)),bounds=(0,None),method='highs')
    print("find",dmax,res.status,res.fun,flush=True)
    if res.status==0:printz(res.x[:60]-res.x[60:])


if __name__ == '__main__':
    M = compressed()
    print('distinct vectors', len(M), flush=True)
    find(.5)
