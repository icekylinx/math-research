"""Exact endpoint and cubic identities in the proof of the smallest-radius bound."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError('Run without -O to enable the checks.')

K, B, M, rho = Q(71,72), Q(12,5), Q(17,12), Q(17,20)
P, c, q = K*B, K*(1+rho)**2/(4*rho), 2*K-1
for t, h in ((Q(1,2), Q(5,16)), (Q(1), Q(7,9)), (Q(2,7), Q(1,7))):
    assert (1-q*(1-t)-h)**2 < (1-q*q)*t*(2-t)
assert 1-q < Q(5,16)
assert P < M*(2-Q(5,16))
assert P < Q(3,2)+M*(Q(3,2)-Q(7,9))
assert 2*M < 3


def cubic(f):
    """Recover a,b,c,d of ax^3+bx^2+cx+d from four exact values."""
    l, d, r, s = (f(Q(i)) for i in (-1,0,1,2))
    b = (r+l)/2-d
    a = (s-d-4*b-(r-l))/6
    return a, b, (r-l)/2-a, d


def discriminant(a,b,c,d):
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d


for T, h in ((Q(2,7), Q(1,7)), (Q(1), Q(7,9))):
    for equal in (True,False):
        def f(x):
            y = (3-x)/2 if equal else M
            z, H = 3-x-y, P+h*x
            return (6*T-1)*x*y*z-x*(B-2*y)*(B-2*z)-(H-2*x)*(H*(y+z)-4*y*z)
        p = cubic(f)
        assert p[0] < 0 and discriminant(*p) < 0 and f(M) > 0
        print(T, 'y=z' if equal else 'y=M', 'leading', p[0],
              'discriminant', discriminant(*p), 'value at M', f(M))

assert (1-c*c)*(1-Q(4,49)) > Q(1,81)
assert 2*K/(3*rho)-3*c/5 > Q(11,63)
assert 4*K/(9*rho)>Q(25,63)
print('All smallest-radius tests passed.')
