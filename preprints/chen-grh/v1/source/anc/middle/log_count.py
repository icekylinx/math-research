"""Positive upper volume of Rosser moduli on a fixed log grid, for arbitrary D."""
from bisect import bisect_left,bisect_right
from decimal import ROUND_CEILING, ROUND_FLOOR
from functools import lru_cache
from math import comb
import numpy as np
from all_moduli import D, RHO, num, highint, lowint, up, guard, eps, primes, LOG2

CUT=1000000
@lru_cache(maxsize=1)
def ps():return [p for p in primes(CUT) if p not in (2,3,5,11)]
@lru_cache(maxsize=40000)
def prime_cell(i,step):
    lo=i*step;hi=lo+step;x=lo.exp();X=hi.exp()
    if x<CUT:
        # Both rounded endpoints enlarge the half-open real cell. Endpoint duplication is safe.
        small=bisect_right(ps(),min(CUT,int((X+guard(X)).to_integral_value(rounding=ROUND_FLOOR))))-bisect_left(ps(),max(2,int((x-guard(x)).to_integral_value(rounding=ROUND_CEILING))))
        if X<=CUT:return small
        x=D(CUT);lo=x.ln()
    else:small=0
    return small+highint((X-x+eps(lo)*(X+x))/lo)
def fup(n):return np.nextafter(float(n),np.inf)
@lru_cache(maxsize=200)
def buckets(logD,step):
    step=num(step);logD=num(logD)
    J=highint((logD+RHO.ln())/step);K=highint(logD/step)
    E=np.zeros(J+1);O=np.zeros(J+1);E[0]=1
    minlog=lowint(D(7).ln()/step)
    for i in range(K//3,minlog-1,-1):
        n=prime_cell(i,step)
        if not n:continue
        e=E.copy();o=O.copy()
        for prev,even in ((E,True),(O,False)):
            for k in range(1,min(n,J//i)+1):
                last=k if (k%2==1)==even else k-1
                end=min(J-k*i,K-(last+2)*i) if last else J-k*i
                if end<0:break
                mult=fup(comb(n,k));out=e if (even==(k%2==0)) else o
                start=k*i;sl=slice(start,start+end+1)
                term=np.nextafter(prev[:end+1]*mult,np.inf)
                out[sl]=np.nextafter(out[sl]+term,np.inf)
        E,O=e,o
    assert np.all(np.isfinite(E)) and np.all(np.isfinite(O))
    # Group by the product of the lower-endpoint weights, with a whole-dyadic conductor lift.
    counts={};base=D(7).ln();lift=base/(base-step)
    for j,n in enumerate(np.nextafter(E+O,np.inf)):
        if n<1:continue # The true count at j is an integer.
        k=lowint(j*step/LOG2) if j else -1
        # At an exactly integral boundary, a guarded floor may assign the preceding bucket, still valid.
        counts[k]=counts.get(k,0)+int(np.ceil(n))
    return [(0,1,c) if k==-1 else (2**k,highint((D(k+1)*LOG2*lift).exp()),c) for k,c in sorted(counts.items())]
