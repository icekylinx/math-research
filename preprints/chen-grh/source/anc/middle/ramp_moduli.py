"""One complete-character average per soft modulus for a common smooth selector."""
from functools import lru_cache
from all_moduli import (
    D, num, up, U, BETA, ETA, SIG, HALF, HARD, analytic, moments, qenergy,
)
from decimal import ROUND_FLOOR
AH=D(5); WIDTH=D('.4')
HARD_CONDUCTORS=(1,3,5,11,15,33,55,165)
@lru_cache(maxsize=20000)
def q_norm(lo,hi,ml,eta=ETA):
    z=BETA*lo;Z=BETA*hi;end=(1-2*eta)*hi;r=D(max(1,ml));s=SIG
    def norm(a,b):
        k=1+int(up((b.exp()-a.exp())/(2*r)).to_integral_value(rounding=ROUND_FLOOR))
        return ((s-HALF)*(Z-a)).exp()*(k*qenergy(s,a,b)).sqrt()
    bulk=norm(z,end);t=z;parts=D(0)
    while t<end:
        v=min(end,t+2);parts+=norm(t,v);t=v
    return up(min(bulk,parts))
@lru_cache(maxsize=500)
def rampcoef(lo,hi,a,h,eta=ETA):
    u=eta*lo;v=eta*hi;s=SIG;d=s-HALF
    c0,b0=analytic(u,v,s,a);c1,b1=analytic(u+h,v+h,s,a)
    tail=(-(a+d)*h).exp();den=1-(-a*h).exp()
    return up((c0+tail*c1)/den),up((b0+tail*b1)/den)
@lru_cache(maxsize=20000)
def one(lo,hi,ml,mh,a=AH,h=WIDTH,eta=ETA):
    c,b=rampcoef(lo,hi,a,h,eta);j0,j1,j2,_=moments(SIG)
    g2=D(0)
    for hard in HARD_CONDUCTORS:
        if mh==1 and hard==1:continue
        g=max(D(0),b+c*D(hard*mh).ln())
        g2+=g*g*j0+2*g*c*j1+c*c*j2
    expn=-HALF+(SIG-HALF)*(1-BETA-2*eta)
    return HARD*hi*hi/2*(expn*lo).exp()*q_norm(lo,hi,ml,eta)*g2*(1+D('1e-38'))
