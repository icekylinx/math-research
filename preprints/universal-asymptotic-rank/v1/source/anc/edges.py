"""Weighted common-edge estimates for all m >= 4.

Run with Python 3.10+ and SymPy. Polynomial expansion is over QQ.
A common denominator on each coordinate line keeps the conversion
to Bernstein coefficients in exact integer arithmetic.
"""
from itertools import product
from math import comb, lcm, isqrt
from sympy import Poly, Rational as R, symbols

x, v, y = symbols("x v y")

def bernstein(poly, box, degrees):
    """Return a common denominator and all coefficient numerators."""
    n0, integral = poly.clear_denoms(convert=True)
    den = int(n0)
    data = {idx:int(val) for idx,val in integral.terms()}
    assert all(old <= new for old,new in zip(poly.degree_list(), degrees))
    for axis, (n, interval) in enumerate(zip(degrees, box)):
        lo, hi = map(R, interval)
        d = lcm(int(lo.q), int(hi.q))
        a, b = int(d*lo), int(d*hi)
        scale = lcm(*(comb(n,j) for j in range(n+1)))
        den *= scale*d**n
        # Coefficients of t^j on [a/d,b/d]. Choose j of the n
        # factors in a product of i copies of b/d and n-i copies of a/d.
        matrix = []
        for j in range(n+1):
            row = []
            m = scale//comb(n,j)*d**(n-j)
            for i in range(n+1):
                value = m*sum(comb(i,k)*comb(n-i,j-k)*a**(j-k)*b**k
                              for k in range(max(0,i+j-n),min(i,j)+1))
                if value:
                    row.append((i,value))
            matrix.append(row)
        out = {}
        for idx, val in data.items():
            for i, weight in matrix[idx[axis]]:
                key = idx[:axis]+(i,)+idx[axis+1:]
                out[key] = out.get(key,0) + val*weight
        data = out
    return den,{idx:data.get(idx,0) for idx in product(*(range(n+1) for n in degrees))}

half=R(1,2)
a=R(6,17)
r=R(1,4)
b=R(31,40)
def downroot(q):
    return R(isqrt(int(10**6*q)),1000)
def sine(t):
    return downroot(t*(2-t))
def p(z):
    return z if isinstance(z,Poly) else Poly(z.expand(),x,v,y,domain="QQ")
def setup(A,largest,X,V):
    H=1+A*A*x*x
    h=1-A*A*x*x
    s=2*A*x
    k,g=(h,s) if A==r else (H,0)
    lo=downroot(1-V**2/16)
    D=y*(1+x*(v*v-2*a*lo*v))
    u=2*x*x*v*v
    c0=1-u
    s0=2*x*v

    # T, W and B are H times the bounds A, w and S.
    T=(k+h)*(1+x*(1-D))-H-k*c0-g*s0*lo
    W=H+T-h*c0+s*s0 if A==a else 2*h*(x*(1-D)+u)
    B=h*s0+s*c0
    z=1-b if largest else b
    c=h*(1-z)+s*sine(z)
    ss=h*(sine(z)+R(1,1000))-s*(1-z)
    b0=H-h
    rho=x*(b+x/2) if largest else 0*x
    L=1-x/2
    U1=downroot(1-X**2/4)
    V1=x*downroot(1/X-R(1,4))
    b1=H-(h*(1-L)+s*U1)

    def gap(t,U,V):
        # H^2 times 2(1+mu) minus the upper bound for J_rho(t).
        B1=H-h*(1-t)-s*U
        B2=H-h*t-s*V
        J=(T+B1)**2+(T+B2)**2+(1/x-2)*(T+b0)**2+2*T*s*(s0-U+V)
        K=rho*((T+B1)**2-(2*(t+u-1)/x+3)*H*H)
        return 2*(1+2*x*v*v)*H*H-J-K

    M=gap(b,sine(b),sine(1-b))
    other=gap(L,U1,V1) if largest else gap(half,sine(half),sine(half))
    yield 'Delta',p(other-M)
    E=b+sine(1-b)*x/2-x*x-(x-x*x)*D
    second=(A==a and X==R(1,4))
    if second:
        E=(2*E+3*(1+x-x*x)*(1-D))/5
    H,D,T,W,B,c,ss,M,b1,E,rho=map(p,(H,D,T,W,B,c,ss,M,b1,E,rho))
    if largest or second:
        F=H**2-c*c+c*W
        yield 'Q', 2*c-W
    else:
        F=H**2+W**2*R(1,4)
    N=M-D*(F+B*ss)
    nu=p(7-12*x-R(6,5)*v)
    yield 'P',2*nu*N-D*H*(nu**2*W+2*H+T)
    if largest:
        f=H**2-(H-b1)**2
        yield 'E',E
        yield 'Z',(M-D*(1+rho)*f)*E-D*(1+rho)*T*(2*H+T)*p(1+x-x*x)

def runs():
    split=R(11,16)
    top=R(19,10)
    rows=[('I',a,R(1,5),0,top),
          ('II',a,R(1,4),0,split),
          ('III',r,R(1,4),split,top)]
    assert 2/R(3,4)**2 < top**2
    assert a*a<=R(1,8) and R(255,257)**2 > R(63,64)
    for n,A,X,V0,V1 in rows:
        for largest in (False,True):
            for name,poly in setup(A,largest,X,V1):
                box=[(V0,V1),(0,1)]
                if n=='I':
                    box.insert(0,(0,X))
                else:
                    poly=poly.eval(x,X)
                degrees=list(poly.degree_list())
                if n=='I' and name=='P' and not largest:
                    degrees[1]=9
                if n=='II':
                    if name=='Z':
                        degrees[1]=8
                yield n,largest,name,poly,box,degrees

if __name__=='__main__':
    count=0
    for n,largest,name,poly,box,degrees in runs():
        den,coeffs=bernstein(poly,box,degrees)
        count+=len(coeffs)
        zeros={idx for idx,v in coeffs.items() if v==0}
        expected=set()
        if n=='I' and largest:
            if name=='Z':
                expected={(0,j,3) for j in range(7)}
            if name=='Delta':
                expected={(0,j,k) for j in range(3) for k in range(2)}
        assert zeros==expected
        least=min(value for value in coeffs.values() if value!=0)
        print(n,'large' if largest else 'small',name,tuple(degrees),
              'zeros',len(zeros),'floor(10^6 min_nonzero)',10**6*least//den)
        assert 2000*least>den
    print(count,'coefficients checked')
