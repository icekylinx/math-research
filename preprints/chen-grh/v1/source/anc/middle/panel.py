"""Replay the one-selector, all-physical-modulus certificate on compact panels."""
from pathlib import Path
import sys
from functools import lru_cache
from decimal import ROUND_FLOOR
from all_moduli import D,num,up,U,guard,BETA,ETA
from ramp_moduli import one,AH,WIDTH
from virtual_principal import principal,K0
from log_count import buckets
from coarse_error import bound as coarse
from compact_ordinary import main
from density import density_lower
from transport import ordinary
from normalized_direct import panel as normalized
def calc(lo,hi,eta='.334',dstep='.02',bins=6,den=3000,leveloff='0',dynamic=False):
    lo,hi,eta=map(num,(lo,hi,eta));ld0=D('.44')*lo-4+num(leveloff)
    ld1=D('.44')*hi-4+num(leveloff) if dynamic else ld0
    b=ld0/(lo if dynamic else hi)
    assert 45<=lo<=hi<=1500 and ld1/3<eta*lo and eta>=D(1)/3
    A=normalized(lo,hi,BETA,eta,den,58)
    z=(BETA*lo).exp();f=1+1/(z-2);can_transport=hi-(eta+BETA)*lo<D(19)*D(10).ln()
    p=principal(ld0)[0] if ld0<=D(37) and not dynamic else D(0)
    v=density_lower(hi,BETA) if p else D(0)
    cv=D(0);B=D(0)
    for i in range(bins):
        t=-(1-(1-(-AH*WIDTH).exp())*D(i)/bins).ln()/AH
        etaB=eta if i==0 else eta+t/hi-D('1e-36')
        Mc,ba,c=map(num,main(lo,hi,b,BETA,etaB))
        cv=max(cv,c);bound=Mc*K0
        if p:
            pr=ba*f
            if can_transport:pr=min(pr,ordinary(lo,hi,BETA,eta,t,buthe=True))
            bound=min(bound,pr*p/(2*v))
        B+=bound/bins
    if B*(1/(BETA*(z-2))).exp()/(1-1/(z-1))>D('.49999999999'):B*=f**(1/BETA)
    if dynamic and lo>=400:
        assert num(leveloff)==0
        E=coarse(lo,hi,eta)
    else:E=sum((D(n)*one(lo,hi,ml,mh,AH,WIDTH,eta) for ml,mh,n in buckets(ld1,num(dstep))),D(0))
    B=U(B);E=U(E);m=(A-B-cv*E-guard(A)).quantize(D('.000000000001'),rounding=ROUND_FLOOR)
    return A,B,E,cv,m
