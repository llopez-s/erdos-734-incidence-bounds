"""Exact finite lower bounds from the continuous relaxation. Python 3.10+.
All comparisons in the oracle use Fraction. No feasible object is inferred
to be a design. The symbolic expansion check is in algebra.py.
"""
from fractions import Fraction as Q
from itertools import product
from moment import balanced_abstract, check, energy, exact_ceiling, p, pref_energy, prefix, total


def oracle(n, cap):
    """Minimum over prefixes with one remaining slot at n-1 (n >= 4, cap >= 2).
    Returns minimum energy, minimizing H, last filled prefix slot,
    and the residual number of blocks at n-1.
    """
    cap = Q(cap)
    if type(n) is not int or n < 4 or cap < 2:
        raise ValueError("need n >= 4 and cap >= 2")
    N = p(n)
    k,r = prefix(n,cap)
    check(k <= n-1 and (k < n-1 or not r))
    if k==n-1:
        k-=1
        r=cap
    best=None
    for j in range(1,k+1):
        giant = Q(N-cap*total(j),p(n-1))
        check(0<=giant<=cap)
        def profile():
            yield n-1,giant
            for z in range(j,1,-1):
                yield z,cap
        e,h=energy(profile())
        candidate=e,h,j,giant
        if best is None or candidate < best:
            best=candidate
    e,h=pref_energy(n,cap)
    return min(best,(e,h,k+int(bool(r)),Q(0)))


def bound(n):
    """The least integer cap >=2 at which the real-count test is feasible."""
    hi=max(2,exact_ceiling(n)[0])  # feasible by the prefix alone
    check(pref_energy(n,hi)[0]<=n)
    while hi>2 and oracle(n,hi-1)[0]<=n:
        hi-=1
    return hi


def brute(n,cap):
    """Minimize over all vertices of the real pair-budget polytope."""
    best=None
    v=list(range(2,n))
    for last in v:
        others=[j for j in v if j!=last]
        for bits in product([0,Q(cap)], repeat=len(others)):
            counts=dict(zip(others,bits))
            missing=p(n)-sum(p(j)*b for j,b in counts.items())
            val=Q(missing,p(last))
            if 0<=val<=cap:
                counts[last]=val
                e,h=energy((j,counts[j]) for j in reversed(v) if counts[j])
                if best is None or e<best:
                    best=e
    return best


def main():
    ver=0
    for n in range(4,13):
        for cap in [2,Q(5,2),3,4,Q(7,2),6]:
            v=brute(n,cap)
            check(v==oracle(n,cap)[0],n,cap,v,oracle(n,cap))
            ver+=1
    print("polytope vertex comparisons",ver)
    print("n  minimum integer cap in real relaxation  greedy integer repair succeeded")
    for n in (4,5,7,9,13,16,19,25,29,55,100,121,128,150,225,400,900,
              1600,2500,4096,10000,65536,100000):
        m=bound(n)
        success=balanced_abstract(n,m)[0]<=n
        print(n,m,success)
    # Reconstruct the numerical example in the note without using the
    # repair subroutine. All arithmetic here is rational.
    n=100000
    e,_,j,giant=oracle(n,866)
    check(j==1 and giant==Q(50000,49999))
    check(e-n==Q(2499925000,2499925001))
    items=[(326,748)]+[(s,867-int(s in (291,20,6))) for s in range(325,1,-1)]
    check(sum(p(k)*b for k,b in items)==p(n))
    check(sum(b for _,b in items)==281653)
    f,H=energy(items)
    check(f<=n and (f,H)==balanced_abstract(n,867))
    direct_cost=H**2+sum(b*max(k-H,Q(0))**2/(k-1) for k,b in items)
    check(isinstance(direct_cost,Q) and f==direct_cost)
    print("sample: n=100000, exact gaps at 866 and repaired 867",e-n,f-n)
    # This conclusion is only about a specified cap and the real relaxation.
    for n in (4,9,29,55,144,625,1024,1600,3600):
        m=bound(n)
        check(m>=2)
        if m>2:
            check(oracle(n,m-1)[0]>n)

if __name__=="__main__":
    main()
