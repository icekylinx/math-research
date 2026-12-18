#!/usr/bin/env python3
"""Exact rational certificates for Appendix A (standard library only)."""
from fractions import Fraction as F
from math import comb


def ln_unit(x):
    assert 1 <= x <= 2
    y = (x-1)/(x+1)
    p = 2*sum(y**j/j for j in range(1, 52, 2))
    return p, p+2*y**53/(53*(1-y*y))


LN2 = ln_unit(F(2))


def lg(x):
    k = 0
    while x < 1:
        x *= 2
        k -= 1
    while x >= 2:
        x /= 2
        k += 1
    lo, hi = ln_unit(x)
    return k+lo/LN2[1], k+hi/LN2[0]


def entropy(x):
    return tuple(x*a+(1-x)*b for a,b in zip(lg(1/x),lg(1/(1-x))))


W = [(-1)**l * sum(comb(r,l) << (63-r) for r in range(l,64))
     for l in range(64)]
ETA = {j: sum(F(w,(l+1)**j) for l,w in enumerate(W)) / 2**64
       for j in range(2,43)}


def C(a):
    x = sum((-1)**j * a**j * ETA[j]/j for j in ETA)
    err = (F(1,2**64)+a**43)/(1-a)
    assert x > err and 0 < a < 1
    return (x-err)/LN2[1], (x+err)/LN2[0]


def main():
    lo, hi, d, dp, beta, ell = map(F, ('.0137','.0165','.0365','.0366','.043','.02'))
    assert 0 < d < dp < F(1,2) and 0 < lo < hi < 1
    assert d*lg(d/((1-d)*hi))[0] > beta
    sketch = entropy(dp)[1]-dp*lg(lo)[0]
    t,e,a,out = map(F,('.48237895','.52325745','.323','.48238'))
    c,Ca = C(a)
    b,Ba = C(a/2)
    g = 2/a-1
    assert 0 < a < 1 and g > 1
    assert F(0) < e-t < beta and e/2 < t < out
    assert F(1,2)-ell < t and sketch < t
    assert c-2*Ba > lg(1+lo)[1] and Ca-2*b < lg(1+hi)[0]
    assert (1+g)*Ca-e+g*(e-t) < 0
    mu,rho,dm,r = map(F,('.31909','.017663','.018','1.3593'))
    h,H = entropy(rho)
    assert 0 < rho < F(1,4) and 3*mu < 1 and mu < e
    assert H+rho < 1 and mu*(1-H) > dm
    assert mu*(entropy(2*rho)[1]+2*rho)+ell < e
    assert 1-h-rho < 2*(1-2*rho)*lg(r)[0]
    assert mu*(F(3,2)+lg((r+1/r)/2)[1]) < F(1,2)
    assert max(F(1,2)-dm,max(1-2*mu,mu)+dm,
               (1-mu*(h-rho))/2,1-e+mu*rho) < t
    print('PASS: exact-counting rate')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    main()
