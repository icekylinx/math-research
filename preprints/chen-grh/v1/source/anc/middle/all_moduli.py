"""GRH bounds for smooth primitive prime series and their Mellin moments."""
from decimal import Decimal as D, ROUND_FLOOR, ROUND_CEILING, getcontext
from functools import lru_cache
from math import gcd,isqrt
from pathlib import Path
import subprocess

getcontext().prec=65
BETA=D('.09');ETA=D('.334');SIG=D(2)/3;AQ=D(4);PI=D('3.1415926535897932384626433832795028841971')
MASS=D('.05');RHO=D(17)/361;HARD=D('.3375');ONE=D(1);HALF=D('.5')
def num(x):return D(str(x))
def guard(x):return D('1e-38')*(1+abs(x))
def up(x):return x+guard(x)
def highint(x):return int(up(x).to_integral_value(rounding=ROUND_CEILING))
def lowint(x):return int((x-guard(x)).to_integral_value(rounding=ROUND_FLOOR))
def U(x):return up(x).quantize(D('.000000000001'),rounding=ROUND_CEILING)
def eps(t):return t*t*(-t/2).exp()/(8*PI)
def dh(t):return (2*(-t/2).exp()+D('.0000098'))/t+(-t).exp()

def primes(n):
    v=bytearray([1])*(n+1);v[0]=v[1]=0
    for j in range(2,isqrt(n)+1):
        if v[j]:v[j*j::j]=bytes(len(v[j*j::j]))
    return [i for i in range(2,n+1) if v[i]]
LOGP=[D(p).ln() for p in primes(1000)];LT=D(1000).ln();LOG2=D(2).ln();LOG4=2*LOG2
@lru_cache(maxsize=12000)
def analytic(u,v,s,a):
    d=s-HALF;t0=(d*(d+a)).sqrt()+HALF;assert t0>1 and s+a>1
    C=a/(2*(t0-HALF));eul=sum((p/((t0*p).exp()-1) for p in LOGP),D(0))
    eul+=((1-t0)*LT).exp()*((1+eps(LT))*t0/(t0-1)-sum(LOGP)/1000)/(1-(-t0*LT).exp())
    base=C*(-PI.ln()+((t0+1)/2).ln()+1/(3*t0*t0)+2*eul)
    K=highint(v/LOG2)
    for k in range(2,K+1):
        q=u/k;c=k*s;b=k*a;kk=1+eps(q) if q>=D(599).ln() else LOG4
        coeff=kk*c/(c-1)
        if q>=D(599).ln():coeff=min(coeff,b/((c-1)*(c+b-1))+eps(q)*(c/(c-1)+(c+b)/(c+b-1)))
        base+=coeff*((ONE/k-HALF)*u).exp()
    base+=(LOG2*(1+2/(K*s-1))/(1-(-s*LOG2).exp())+a/(s*(s+a))+(1+a/s).ln()/2)*(-u/2).exp()
    return up(C/u),up(base/u)
@lru_cache(maxsize=8)
def moments(s):
    vals=[D(0)]*4;t=D(0);end=D(512)
    while t<end:
        v=min(end,t+D('.01')*(1+t));den=D(1)
        for j in (1,2,3):den*=t*t+(s+j)**2
        term=D('1.2')*(v-t)/(PI*den.sqrt());k=(1+v/2).ln()
        for i in range(4):vals[i]+=term;term*=k
        t=v
    z=D('1.2')/(PI*end**2);m=HALF;u=end.ln();vals[0]+=z*m
    for i in range(1,4):m=u**i/2+i*m/2;vals[i]+=z*m
    return tuple(up(v) for v in vals)
@lru_cache(maxsize=8000)
def qenergy(s,u,v):
    # Piecewise upper integral with a single error for all reciprocal-prime endpoints.
    sm=dh(u);w=2*s-1
    for j in range(16):
        a=u+(v-u)*j/16;b=u+(v-u)*(j+1)/16
        sm+=(-w*(a-u)).exp()*(1-(-w*(b-a)).exp())/(w*a)
    return up(sm)
