"""Finite moment test for problem 734. Standard library, Python >=3.10.
p(k) counts ordered pairs. No design is inferred from a feasible profile.
"""
from fractions import Fraction as Q
from math import isqrt, sqrt, fsum
from itertools import combinations_with_replacement


def check(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def p(k):
    return k*(k-1)


def total(k):
    return (k**3-k)//3


def prefix(n, M):
    """Fill all sizes through k, then a rational fraction r of the k+1 slot."""
    if type(n) is not int or n < 3 or not isinstance(M,(int,Q)) or M <= 0:
        raise ValueError("need integer n >= 3 and a positive rational cap")
    if M*total(n-1) < p(n):
        raise ValueError("the cap cannot cover the budget with proper sizes")
    N = p(n)
    a, b = 1, 2
    while total(b)*M <= N:
        a, b = b, 2*b
    while a+1 < b:
        j = (a+b)//2
        if M*total(j) <= N:
            a = j
        else:
            b = j
    r = Q(N-M*total(a),p(a+1))
    check(0<=r<M)
    return a, r


def energy(items):
    """Calculate the minimum weighted cost. Input must have decreasing sizes."""
    w, s, t = Q(1), Q(0), Q(0)
    for k,b in items:
        if k*w <= s:
            break
        check(k>=2 and b>=0)
        c = Q(b,k-1)
        w += c
        s += k*c
        t += k*k*c
    return t-s*s/w, s/w


def pref_energy(n, M):
    k, r = prefix(n,M)
    def profile():
        yield k+1,r
        for i in range(k,1,-1):
            yield i,M
    return energy(profile())


def balanced_abstract(n, M):
    """Adjust a prefix to an exact integer pair count without raising the cap.

    Subtract a sum of triangular numbers from an overfull prefix.
    This never increases the cap.
    """
    if type(M) is not int or M < 2:
        raise ValueError("greedy repair requires an integer cap >= 2")
    k,r=prefix(n,M)
    copies=-(-r.numerator//r.denominator)
    rem=copies*p(k+1)+M*total(k)-p(n)
    check(0<=rem<p(k+1) and rem%2==0)
    remove={}
    while rem:
        j=(1+isqrt(4*rem+1))//2
        check(2<=j<=k and p(j)<=rem<p(j+1))
        remove[j]=remove.get(j,0)+1
        check(remove[j]<=M)
        rem-=p(j)
    check(M*total(k)+copies*p(k+1)-sum(p(j)*v for j,v in remove.items())==p(n))
    def profile():
        yield k+1,copies
        for j in range(k,1,-1):
            yield j,M-remove.get(j,0)
    return energy(profile())


def exact_ceiling(n):
    """Locate a feasible integer prefix cap by bracketing locally.

    The predecessor either fails or cannot even meet the pair budget.
    The asymptotic formula provides a convenient starting integer.
    """
    x=sqrt(n)
    estimate=3*x-sqrt(24*x)+16/3
    minimum = (p(n)+total(n-1)-1)//total(n-1)
    M=max(minimum,int(estimate))
    while pref_energy(n,M)[0]>n:
        M+=1
    while M>minimum and pref_energy(n,M-1)[0]<=n:
        M-=1
    check(pref_energy(n,M)[0]<=n and (M==minimum or pref_energy(n,M-1)[0]>n))
    return M,estimate


def real_threshold(q):
    """Floating point check of the asymptotic expansion for n=q^2.
    Use differences of energies around q^2 to avoid loss of precision.
    """
    if q < 10:
        raise ValueError("the asymptotic diagnostic requires q >= 10")
    n=q*q
    ans=3*q-sqrt(24*q)+16/3
    def difference(M):
        k,r=prefix(n,Q(M))
        # H=q+u, sum squared positive parts. Coefficients in u.
        d=2*q
        w=1.0
        terms=[0.]
        for j in range(k+1,1,-1):
            x=j-q
            if 2*w*x<=-d:
                break
            c=(float(r) if j==k+1 else M)/(j-1)
            w+=c
            d-=2*x*c
            terms.append(c*x*x)
        return fsum(terms)-d*d/(4*w)
    lo,hi=ans-15,ans+15
    check(difference(lo)>0>difference(hi))
    for _ in range(50):
        mid=(lo+hi)/2
        if difference(mid)>0:
            lo=mid
        else:
            hi=mid
    return (lo+hi)/2


def direct():
    cnt=0
    for length in range(1,7):
        for sizes in combinations_with_replacement(range(2,10),length):
            ks=list(reversed(sizes))
            c,H=energy((j,1) for j in ks)
            w=[max(Q(0),j-H)/(j-1) for j in ks]
            check(sum(w)==H and c==sum(j*v for j,v in zip(ks,w)))
            check(c==H**2+sum((j-1)*v*v for j,v in zip(ks,w)))
            for L in range(0,max(ks)+1):
                check(c<=L**2+sum(Q(max(0,j-L)**2,j-1) for j in ks))
            cnt+=1
    return cnt


if __name__=="__main__":
    print("small profiles",direct())
    for func,args in [(balanced_abstract,(4,1)),(balanced_abstract,(3,2)),
                      (balanced_abstract,(7,Q(21,4))),(prefix,(4,0)),
                      (prefix,(4,1)),(real_threshold,(7,))]:
        try:
            func(*args)
        except ValueError:
            continue
        raise ArithmeticError("invalid input accepted",func.__name__,args)
    print("rejected 6 invalid inputs")
    print("q prefix-cap greedy-repair-passed real-offset scaled-remainder")
    for q in (10,25,40,64,100,256,625,1024,4096,10000,65536,1000000):
        m,a=exact_ceiling(q*q)
        ok=balanced_abstract(q*q,m)[0]<=q*q
        r=real_threshold(q)
        print(q,m,ok,round(r-a+16/3,7),round((r-a)*sqrt(q),5))
    count=fail=0
    for n in range(1000,40000,43):
        m,a=exact_ceiling(n)
        if balanced_abstract(n,m)[0]>n:
            fail+=1
        check(balanced_abstract(n,m+1)[0]<=n)
        count+=1
    print("other n, adjustments needing extra slack",count,fail)
