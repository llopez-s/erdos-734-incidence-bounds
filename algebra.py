"""Exact coefficient checks for the real asymptotics. SymPy 1.14.0.
These algebraic identities make no assertion about the asymptotic errors.
"""
from sympy import symbols, sqrt, Rational as R, expand, simplify

def check(x):
    value=simplify(x)
    if value!=0:
        raise ArithmeticError(value)


def weighted():
    d=symbols('d',positive=True)
    eta=symbols('eta',real=True)
    a=sqrt(2/d)
    L=a/3
    v=R(1,2)-1/(d-1)
    g=d-3
    check(-2*L+d*a**3/3)
    coeff=L**2+d*(a**2*(eta+R(1,2))-2*d*L*a**3/3 +
                        (g-1)*(a**4/4-L*a**3/3))
    check(coeff-(2*eta+R(2,3)-2/d))
    B=d*(5*d**2+3*d+10)/(18*(d-1))
    check(d**2*(2*(d+1)*L**2-v-(1/d-R(1,3)))-B)
    print("weighted coefficients OK")


def periodic():
    # h=1/u, T is the rescaled top distance, H and t are divided by q.
    h,z,c,delta = symbols("h z c delta")
    a=sqrt(R(2,3))
    b=2*a/3
    D=-160*a/243-c/9
    T=a-z*h+D*h**2
    H=1-a*h/3+z*h**2
    A=3-6*a*h+R(16,3)*h**2+c*h**3
    t=1+b*h+D*h**3
    pair=expand(A*t**3/3-1)
    print("Pair coefficients", [pair.coeff(h,j) for j in range(4)])
    S2=T**3/3+h*T**2/2+(R(1,6)+delta)*h**2*T
    S3=T**4/4+h*T**3/2
    S4=T**5/5
    F=expand(H**2-1 + h*A*(S2+h*(a/3*S2-S3) + h**2*((1-z)*S2+a*a/9*S2-2*a/3*S3+S4)))
    print("Cost coefficients", [F.coeff(h,j) for j in range(4)])
    print("Cost minimum",simplify(F.coeff(h,3).subs(z,-R(1,6))))
    print("Scaled minimum",expand(F.coeff(h,3).subs({z:-R(1,6),c:0})/a))

    for j in range(4):
        check(pair.coeff(h,j))
    target=a*(3*z**2+z+3*delta-R(2837,2430))-2*c/9
    for j in range(3):
        check(F.coeff(h,j))
    check(F.coeff(h,3)-target)
    check(target.subs(z,-R(1,6))-a*(3*delta-R(6079,4860))+2*c/9)
    check(target.diff(z).subs(z,-R(1,6)))
    print("periodic coefficients OK")


if __name__=="__main__":
    weighted()
    periodic()
