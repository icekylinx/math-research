"""Exact bivariate checks for the light radii in order seven."""
from math import comb, isqrt
from sympy.polys.rings import ring
from sympy.polys.domains import QQ as Q

if not __debug__:
    raise RuntimeError('Run without -O to enable all checks.')

R, U, Z = ring('U Z', Q)
K = Q(71, 72)
P = 8*K/3
c = K*Q(1369, 1360)
u0, u1, q = 2*(1-c*c), Q(3, 10), Q(18, 25)


def lower_root(a):
    return Q(isqrt(int(a*10**6)), 10**3)


def corners(f):
    return [R(f).evaluate([(U, i), (Z, j)]) for i in (0, 1) for j in (0, 1)]


def bilinear(a, b, c, d):
    return (1-U)*((1-Z)*a+Z*b)+U*((1-Z)*c+Z*d)


def support(u, v):
    def values(i, j):
        p = 1-2*(1-K)*i/(i+j) if i else Q(1)
        h = 2*K-p
        return (p*(1-i)+lower_root((1-p*p)*i*(2-i)),
                h*(1-j)+lower_root((1-h*h)*j*(2-j)))
    pairs = [values(i, j) for i, j in zip(corners(u), corners(v))]
    return tuple(bilinear(*x) for x in zip(*pairs))


def bernstein(f):
    """Minimum tensor-product Bernstein coefficient at the actual degrees."""
    m, n = f.degrees()
    result = [[Q(0) for _ in range(n+1)] for _ in range(m+1)]
    for (i, j), a in f.items():
        for k in range(i, m+1):
            for l in range(j, n+1):
                result[k][l] += a*Q(comb(k,i)*comb(l,j), comb(m,i)*comb(n,j))
    least = min(map(min, result))
    assert least > Q(1, 4000)
    return (m, n), int(least*10**6)


def rectangle(zl, zh, ul, uh, s=0, b=0, capped=False):
    z, u = zl+(zh-zl)*Z, ul+(uh-ul)*U
    r, H, y = 1+z/3, Q(19,18)+Q(1,4)*z, 1-z
    e = H-r
    D = (q*r*(u-u0)-s)/b if b else 2*e
    # All expressions here are multi-affine in the two unit coordinates.
    # For -e <= d <= D, the minimum of x is obtained at D, that of w at -e.
    assert min(corners(D+e)) >= 0 and max(corners(D)) <= Q(1,8)
    assert min(corners(r-D)) >= Q(7,8)
    assert min(corners(r-2*e)) >= Q(8,9)
    assert max(corners(r+D-e)) < Q(5,4)
    assert max(corners(H)) < Q(7,6)
    assert min(corners(y)) >= Q(2,3) and max(corners(y)) <= 1
    assert min(corners(2*r-e)) >= Q(19,10)
    assert max(corners(2*r-e)) <= Q(11,5)
    assert r+4*e == R(Q(11,9))
    assert min(corners(r+4*e-9*D)) > 0  # minimum of 5x-4w
    assert min(corners(r-14*e)) > 0     # minimum of 5w-4x
    x, w = r-D, r+D-e
    m = Q(2,3)+(2*z-u)/5 if capped else 1-u
    assert min(corners(1-u-m)) >= 0 and min(corners(2*m+u-1)) >= 0
    if capped:
        for v in (m, 1-u):
            A, B = support(u, v)
            E = 2*x*y*(3*(u+v)-Q(3,2))+(x-y)**2-(P-A*x-B*y)**2
            print('E', bernstein(E))
    row(x,u,m,(y,w,H))


def row(x,u,m,Y):
    A, B = zip(*(support(u, v) for v in (m, 1-u-m, 0)))
    for radius in (x,*Y):
        assert min(corners(radius)) > 0 and max(corners(radius)) < P/2
    assert min(corners(A[1])) >= Q(3,8)
    for support_value in (*A,*B):
        assert min(corners(support_value)) >= 0 and max(corners(support_value)) <= 1
    for t in (A, B):
        for i in (0,1):
            assert min(corners(t[i+1]-t[i])) >= 0
    S = 2*x*Y[0]*Y[1]*Y[2]*(1+3*u)
    for j in range(3):
        S -= Y[j-1]*Y[j-2]*((P-A[j]*x-B[j]*Y[j])**2-(x-Y[j])**2)
    print('J', bernstein(S))


def largest():
    assert 1+3*Q(2,99) == Q(19,18)+Q(2,99)/4
    z = Q(2,99)+Q(31,99)*Z
    y = 1-z
    H = Q(19,18)+Q(1,4)*z
    h = (2+z)/3
    for u,v in ((0,h),(0,1),(1-h,h)):
        A,B = support(u,v)
        E = 2*H*y*(3*(u+v)-Q(3,2))+(H-y)**2-(P-A*H-B*y)**2
        print('largest cap', bernstein(E))
    X = H+(Q(5,4)-H)*U
    assert min(corners(h)) >= Q(1,2) and max(corners(h)) <= Q(5,6)
    assert min(corners(H-y)) >= 0 and max(corners(H)) < Q(5,4)
    assert min(corners(3+z-2*X)) > 0
    for u,m in ((0,h),(1-h,h),(Q(5,6),Q(1,6))):
        row(Q(5,4),u,m,(Q(2,3),)*3)
        row(X,u,m,(y,3+z-2*X,X))


def smallest(zl,zh,vl,vh):
    z = zl+(zh-zl)*Z
    U0 = vl+(vh-vl)*Z
    h = Q(5,6)+3*z/4
    y = 1-z
    H = Q(19,18)+Q(1,4)*z
    w = 4-y-2*H
    assert min(corners(w)) > 0 and min(corners(H-w)) >= 0
    assert min(corners(h)) >= Q(3,4) and max(corners(h)) <= 1
    assert min(corners(U0)) >= 0 and max(corners(U0)) <= Q(1,2)
    J = y*y*(1-c*c)*U0*(2-U0)-(c*y*U0-Q(5,72)-z)**2
    print('loss', bernstein(J))
    for u in (U0,Q(1,2)):
        for v in (h-u,1-u):
            A,B=support(u,v)
            E=2*y*w*(3*(u+v)-Q(3,2))+(y-w)**2-(P-A*y-B*w)**2
            print('cap', bernstein(E))
    for u,m in ((U0,h-U0),(Q(1,2),Q(1,2)),(Q(5,6),Q(1,6))):
        row(y,u,m,(w,H,H))


largest()
smallest(0,Q(1,9),Q(4,32),Q(9,32))
smallest(Q(1,9),Q(2,9),Q(9,32),Q(15,32))

data = [(Q(0), Q(1,9), Q(1,18), Q(5,3)),
        (Q(1,9), Q(2,9), Q(1,54), Q(5,3)),
        (Q(2,9), Q(1,3), Q(1,54), Q(11,5))]

for a, z, s, b in data:
    assert ((b+s)/q-b*c+u0)**3 < 27*b*b*(1-c*c)*(2-u1)/4
    cut = min(u1, Q(5,12)-z/2)
    rectangle(a,z,u0,cut,s,b,True)
    if cut < u1:
        rectangle(a,z,cut,u1,s,b)
rectangle(Q(0),Q(1,3),u1,Q(5,6))

# Bounds entering the differentiation argument.
assert Q(11,5) < P < Q(19,5)
assert P*(13*P/7-4) > 2
assert P*(Q(22,5)-P)/Q(7,8) < 6
assert Q(5,8)*(2*P-Q(11,8)*(Q(19,10)+Q(7,8)**2)) < 1
for t in (Q(4,5), Q(5,4)):
    assert 2 > 6*max(0,1-t)+t*t
print('All angular tests passed.')
