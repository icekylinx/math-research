"""Rational identities for the six distances and the three concluding lines."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError('Run without -O to enable the checks.')

K = Q(71,72)
rho = Q(17,20)
c = K*(1+rho)**2/(4*rho)
a, h = 2*K*K/9, Q(7,8)-Q(1,3)
b = 2*h/(Q(3,2)-a)
sigma = K**-2-Q(1,9)
assert 1+K/3+K*K/9 < Q(3,2)
assert 3/(4*K*K) > Q(7,8)**2
assert (1+1/(4*sigma))/(K*K) < Q(7,6)**2

def polynomial(t):
    A = 1-b*K*K*t/3
    B = h+b*t*(1-K*K/9)
    return 2*sigma*(1+t)*A-(3-t)*B

p, r = polynomial(0), polynomial(1)
q = 4*polynomial(Q(1,2))-p-r
assert min(p,q,r) > 0
print('Positive coefficients in (1-t)^2, t(1-t), t^2:', p, q, r)

scale = K/(4*rho)
g = b*(Q(7,2)-6*a)
assert -4*c/3+scale*(4+g) > Q(3,8)
assert scale*(4*h-g) > Q(1,16)
assert scale*2*h > Q(5,16)
assert Q(3,8)-Q(5,72) == Q(11,36)

# Three-site lower bound and cancellation of z on the middle third.
t = Q(5,6)
assert (1-2*Q(1,18))/(1+Q(1,18)) >= t
assert (1-t*t)/(K*K)+t*t/9 >= (Q(1,3)+7*(1-t)/4)**2
scale = K/(3*rho)
assert 2*scale-c > -Q(2,9)
assert c+2*scale/3 > Q(5,4)
assert scale*Q(7,2) > Q(4,3)
assert Q(11,36)-Q(15,16)/9 >= Q(1,5) and Q(5,16) >= Q(1,4)
assert 4*Q(15,16) == 3*Q(5,4)
assert (4*Q(11,36)-3*Q(2,9))/7 == Q(5,63)
assert (4*Q(5,16)+3*Q(4,3))/7 == Q(3,4)
assert -Q(2,9)+Q(5,4)*Q(2,9) == Q(1,18)

# Upper bounds by the chord over [-E,0]. Both sides are affine in Delta.
for i, (E, eta, b, p, q, A, B) in enumerate([
        (Q(1,18), Q(1,18), Q(5,3), Q(1,5), Q(1,4), Q(1,6), Q(4,9)),
        (Q(1,18), Q(1,54), Q(5,3), Q(5,63), Q(3,4), Q(1,18), Q(8,9)),
        (Q(1,18), Q(1,54), Q(11,5), Q(1,18), Q(4,3), Q(1,18), Q(56,45))]):
    assert Q(1,18)-Q(i,9)/12 <= E
    assert 0 < eta <= b*E
    assert 3*eta == A and 2*(b-eta/E)/3 == B
    assert p >= A and p+3*E*q >= A+3*E*B
print('All order-seven distance and closure identities passed.')
