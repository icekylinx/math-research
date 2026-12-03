"""Verify the one-sided weighted prime sum for every physical Selberg truncation."""
from all_moduli import D,PI,primes,eps,guard
c=250000;t=D(0);theta=D(0);C=D(c);u=C.ln()
for p in primes(c):
    l=D(p).ln();theta+=l
    if p>2:
        t+=l/(p-1)
        assert t+guard(t)<l
assert t-u+guard(t)<D('-1.2677')
extra=1+eps(u)-theta/C+2*(-u/2).exp()*(u*u+4*u+8)/(8*PI)+(u+2)/(C-2)
assert extra+guard(extra)<D('.048')
print('PASS mixed-Selberg odd-prime anchor and analytic continuation')
