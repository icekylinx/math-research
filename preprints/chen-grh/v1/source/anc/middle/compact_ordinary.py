"""Directed shifted B mass with the q-prime prefix and local product computed exactly.
Use for small z and logN panels; all calls are independent of the distribution-error method.
"""
from functools import lru_cache
from decimal import Decimal as D,ROUND_FLOOR
import numpy as np
from numeric_center import M,P,EG,K0,PI,ex,ln,eps,dh,dec,U10,dir_log1p_ratio
from numeric_base import PR,upfloat,dnfloat,fu,fd,guard
CUT=250000
@lru_cache(None)
def prefix():
    # Outward bounds from correctly rounded Decimal, shared by all subsequent evaluations.
    lp=np.asarray([dnfloat(ln(D(int(p)))) for p in PR])
    weights=fu(1./PR.astype(float));return lp,weights
@lru_cache(maxsize=1000)
def center(l0,l1,be,et,nv=160,nu=1200):
    logs,recip=prefix();a=be*l0;uhi=1-2*et
    zlo=ex(a);it=int(np.searchsorted(PR,int((zlo-guard(zlo)).to_integral_value(rounding=ROUND_FLOOR)),side='left'))
    nq=len(PR)-it;ufi=fd(logs[it:]/upfloat(l1))
    start=max(be,ln(D(CUT))/l1)
    if start<uhi:
        u=[start+(uhi-start)*j/nu for j in range(nu+1)]
        un=np.asarray([dnfloat(x) for x in u[:-1]])
        wt=np.asarray([upfloat(ln(r/l)) for l,r in zip(u,u[1:])])
    else:un=np.empty(0);wt=np.empty(0)
    x=np.r_[ufi,un];ww=np.r_[recip[it:],wt]
    e=dnfloat(et);cdf=lambda v:6*v*v-8*v**3+3*v**4;sm=D(0)
    for j in range(1,nv+1):
        v=D(j)/nv;w=upfloat(1+ln(v)/l1);s=fu(w-x)
        n=fu(s-fd(2*e));q=dir_log1p_ratio(n,e);parts=np.zeros(len(x));hit=n>0
        parts[hit]=fu(q[hit]/s[hit]);tot=fu(np.sum(fu(parts*ww))*(1+4e-16*len(x)))
        sm+=(cdf(v)-cdf(v-D(1)/nv))*D.from_float(float(tot))
    return sm+guard(sm)
@lru_cache(maxsize=1000)
def local_v(z):
    v=D(1)
    for pp in PR:
        p=int(pp)
        if p>=z:break
        if p>2:v*=D(p-2)/(p-1)
    return v
def main(l0,l1,b,be='.09',et='.334'):
    l0,l1,b,be,et=map(dec,(l0,l1,b,be,et))
    assert 45<=l0<=l1 and et>=D(1)/3 and et<=D('.37') and ex(et*l0)>CUT
    z=be*l0;y=et*l0;dqt=dh(max(ln(D(CUT)),z));dq=dh(z);dy=dh(y)
    top=1-2*et;st=max(be,ln(D(CUT))/l1)
    jq=max(D(0),ln((1-st-et)/et)/(1-st)) if st<top else D(0)
    hq=ln(top/be)+dq;hp=ln((1-be-et)/et)+dy
    mass=center(l0,l1,be,et)+dqt*jq+dy*hq/(2*et)+eps(y)*(3*P+M/y)/(2*M*et)*hq*hp
    k0=K0 if y>=20 else max(K0,ex(D('.000003')+2*ex(-y/2)/y+D('.000006836')/y))
    assert ex(y)>=1090697
    if ex(be*l1)<CUT:
        zv=ex(be*l1)
        # local_v(x) uses strict <x; take ceil(z)+1 as a safe lower denominator.
        zsup=int((zv+guard(zv)).to_integral_value(rounding=ROUND_FLOOR))+2
        vlo=local_v(zsup)-D('1e-40')
        c=D(CUT);lc=ln(c)
        vcap=local_v(CUT)+D('1e-40')
        du=2*ex(-lc/2)/lc+D('.000006836')/lc+D('.000002964')/y
        coeff=EG*k0/b*(vcap*lc/(l0*vlo))*ex(du)*(1+1/(ex(z)-2))
        conv=1/(D('.1')*l0*vlo)
    else:
        coeff=EG*k0*be/b*ex(dq)*(1+1/(ex(z)-2))
        conv=be/(D('.1')*D('.738'))
    refund=coeff*mass*ex(1/(be*(ex(z)-2)))/(1-1/(ex(z)-1))
    if refund>D('.5'):coeff*=(1+1/(ex(z)-2))**(1/be)
    return U10(coeff*mass),U10(mass),U10(conv)
