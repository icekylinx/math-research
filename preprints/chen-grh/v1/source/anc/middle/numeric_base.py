"""Directed elementary primes, harmonic increments, and fixed-point array operations."""
import argparse
import math
from bisect import bisect_left
from decimal import Decimal as D,getcontext,ROUND_CEILING,ROUND_FLOOR
from functools import lru_cache
import numpy as np
getcontext().prec=70
Q=2**30
PFX=10**15
CUT=250000
GAMMA_MIN=D('.5772')
def dec(x):return x if isinstance(x,D) else D(str(x))
def guard(x):return D('1e-42')*(1+abs(x))
def ceil(x):return int(x.to_integral_value(rounding=ROUND_CEILING))
def up(x,scale=Q):return ceil((x+guard(x))*scale)
def ceildiv(a,b):return (a+b-1)//b
def mul(x,a):
    """Upward product x*a/Q, with integer arrays or scalars, no overflow."""
    return a*(x//Q)+(a*(x%Q)+Q-1)//Q

def getprimes(n):
    b=bytearray(b'\1')*(n+1);b[:2]=bytes(2)
    for p in range(2,math.isqrt(n)+1):
        if b[p]:b[p*p::p]=bytes((n-p*p)//p+1)
    return np.nonzero(np.asarray(b,dtype=np.uint8))[0].astype(np.int64)

PR=getprimes(CUT)
sum2=np.zeros(len(PR)+1,dtype='int64')
sum1=sum2.copy()
for a,ds in ((1,sum1),(2,sum2)):
    np.cumsum((PFX+PR[1:]-a-1)//(PR[1:]-a),out=ds[2:])
LOGCUT=D(CUT).ln()
@lru_cache(maxsize=20000)
def expv(t):return t.exp()
def idxpr(t):
    val=expv(t)
    return int(np.searchsorted(PR, int((val+guard(val)).to_integral_value(rounding=ROUND_FLOOR)),side='right'))
def interval_mass(a,b,prefix,first=0):
    """Upper ∑1/(p−k), exp(a)<p≤exp(b); an endpoint prime can cost an extra atom."""
    if a>=b:return D(0)
    m=D(0)
    if a<LOGCUT:
        # Conservatively include a lower-end atom if the cut is a prime to interval precision.
        av=expv(a); ai=int((av-guard(av)).to_integral_value(rounding=ROUND_CEILING))
        i=max(first,int(np.searchsorted(PR,ai,side='left')))
        j=idxpr(min(b,LOGCUT));m+=D(max(0,int(prefix[j]-prefix[i])))/D(PFX)
    if b>LOGCUT:
        aa=max(a,LOGCUT)
        # BJS Lemma 16 and Johnston--Starichkova Lemma 3.2, endpoint inclusive.
        m+=(b/aa).ln()+2*expv(-b/2)/b+D('.000006836')/b
        m+=D('.000002964')/aa+1/expv(b)+D(2)/(expv(aa)-3)
    return m+guard(m)
def v_lower_check():
    # Uniform V(x)≥.65/log x for every x≥97.
    from fractions import Fraction as F
    v=F(1)
    for p in PR:
        if p>=97:break
        if p>2:v*=F(int(p)-2,int(p)-1)
    h=D(97).ln()
    ep=D(2)/D(97).sqrt()/h+D('.000006836')/h+D('.000002964')/h+1/D(97)+D(2)/94
    chk=D(v.numerator)/v.denominator*h*expv(-ep)
    assert chk-guard(chk)>D('.65')
v_lower_check()
def v_lower_small():
    v=D(1)
    for p in PR:
        if p>=41:break
        if p>=3:v*=D(int(p)-2)/(int(p)-1)
    z=D(41).ln();d=(2*expv(-z/2)+D('.0000098'))/z+1/D(41)+D(2)/38
    assert v*z*expv(-d)-guard(v)>D('.58')
v_lower_small()

def upfloat(x):
    return np.nextafter(float(x+guard(x)),np.inf)
def dnfloat(x):
    return np.nextafter(float(x-guard(x)),-np.inf)
def fu(x):return np.nextafter(x,np.inf)
def fd(x):return np.nextafter(x,-np.inf)


def mark_discrepancy(a):
    x=expv(a)
    return 2*expv(-a/2)/a+D('.0000098')/a+1/x+1/(x-1)+D('1e-40')

