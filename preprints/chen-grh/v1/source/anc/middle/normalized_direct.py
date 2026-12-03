"""Whole-panel Buchstab bound with relative log-modulus cells and an integrated soft tail."""
from numeric_base import *
from moving_harmonic import discrepancy
P=D('.088889');M=D('.05');CP=D('.082');C1=D('.101419');PROD_ANCHOR=D(CUT);LA=LOGCUT
def group_fixed(x,w,jmax,js,j,m,WMAX):
    em=up(expv(m));assert em<2*Q
    xx=x.copy();ww=w.copy();power=D(1);r=0
    while True:
        r+=1;power*=m/r
        k=np.minimum(jmax,js+r*j);coef=up(power)
        xx+=mul(w[k] if r%2 else x[k],coef);ww+=mul(x[k] if r%2 else w[k],coef)
        if expv(m)*power*m/(r+1)*D(WMAX)<D('.25'):break
    return np.minimum(Q,mul(xx+1,em)),np.minimum(WMAX,mul(ww+1,em))
@lru_cache(maxsize=500)
def panel(lo,hi,beta,eta,den=2600,hard=58):
    lo,hi,beta,eta=map(dec,(lo,hi,beta,eta));width=D('.4');ar=D(5);rho=expv(-ar*width)
    assert D('42.83')<=lo<=hi<=1500 and eta>=D(1)/3 and eta+width/lo<=D('.45')
    dx=lo/den;jmax=ceil(D('.88')*den);js=np.arange(jmax+1,dtype=np.int64)
    pv=beta*hi;start=beta*lo;vlow=(D('.65') if expv(start)>97 else D('.58'))/pv
    WMAX=up(P/M*hi/vlow);assert WMAX<2**53
    eb=np.array([upfloat(expv(min(D(0),i*dx-lo/2))) for i in range(jmax)])
    infl=np.array([upfloat(1+P/M*(1/lo+expv(i*dx-lo))) for i in range(jmax)])
    r=np.array([dnfloat(min(eta*lo-D(2).ln(),(lo-i*dx-lo.ln())/2)) for i in range(jmax)])
    t=np.array([upfloat(i*hi/den) for i in range(jmax)])
    vh=D(1);hlog=D(0);jensen=D(0)
    for h in range(hard+1):
        if h:
            p=int(PR[h]);l=D(p).ln();k=np.minimum(jmax,js+ceil((l+guard(l))/dx))
            xx=np.minimum(Q,ceildiv((p-1)*x+w[k],p-2));w=np.minimum(WMAX,ceildiv((p-1)*w+x[k],p-2));x=xx
            vh*=D(p-2)/(p-1);hlog+=l/2;jensen+=l/(p-1)
        ef=upfloat(D(2)**h/M);ep=upfloat(CP/M*expv(-lo/2));tr=upfloat(P/M*hi/vh)
        er=fu(fu(fu(eb*ef)*fu(upfloat(C1)*fu(t+upfloat(hlog))))+ep);er[js[:-1]*2>den]=1e6
        B=np.maximum(fd(dnfloat(vh)*r),fd(r-upfloat(jensen)))
        caps=np.minimum(tr,np.minimum(fu(fu(upfloat(lo)*infl)/B),fu(1+er)))
        X=np.r_[np.minimum(Q,np.ceil(fu(er*Q))).astype(np.int64),np.int64(Q)]
        W=np.r_[np.maximum(0,np.ceil(fu(fu(caps-1)*Q))).astype(np.int64),np.int64(WMAX)]
        if h==0:x,w=X,W
        else:x,w=np.minimum(X,x),np.minimum(W,w)
        if h<hard and D(int(PR[h+1])).ln()>=pv:break
    # An independent Selberg upper envelope is valid after every partial sieve.
    # For the scalar at index j the last unconstrained array entry stays global.
    def constrain(w,frac):
        positive=fd(r-upfloat(frac*lo))
        den0=np.maximum(fd(dnfloat(vlow)*r),positive)
        W=np.maximum(0,np.ceil(fu(fu(fu(fu(upfloat(lo)*infl)/den0)-1)*Q))).astype(np.int64)
        w[:-1]=np.minimum(w[:-1],W)
    stop=min(pv,LA);first=h+1
    constrain(w,min(beta,stop/lo))
    for j in range(1,ceil(stop/dx)+1):
        m=interval_mass((j-1)*dx,min(stop,j*dx),sum2,first)
        if m>D('1e-40'):
            x,w=group_fixed(x,w,jmax,js,j,m,WMAX)
            constrain(w,min(beta,D(j)/den))
    if pv>LA:
        left=LA/hi
        for j in range(max(1,int(left*den)),ceil(beta*den)+1):
            a=max(left,D(j-1)/den);b=min(beta,D(j)/den)
            if not a<b:continue
            at=max(LA,a*lo)
            step=(b/a).ln()+discrepancy(at,at,2,False)
            x,w=group_fixed(x,w,jmax,js,j,step,WMAX)
            constrain(w,min(beta,max(b,LA/lo)))
    # For the entire ramp-average mark only its upper threshold moves. The
    # layer-cake jumps see their own exact minimum lower-end discrepancy.
    assert np.all(w[1:]>=w[:-1])
    end=eta*hi+width;m0=D(0);sq=D(0);upper=eta+width/lo
    prev=D(0)
    for j in range(max(1,int(beta*den)),ceil(upper*den)+1):
        a=max(beta,D(j-1)/den);b=min(upper,D(j)/den)
        if not a<b:continue
        H=1+D(int(w[min(j,jmax)]))/Q
        wt=1 if a<=eta else max(D(0),(expv(-ar*(a-eta)*lo)-rho)/(1-rho))+D('1e-40')
        m0+=wt*(b/a).ln()*H
        m0+=max(D(0),H-prev)*discrepancy(a*lo,a*hi)
        prev=H
    # The same normalized profile can also sum the physical prime prefix directly.
    # Only the first-power scalar changes; the positive-sieve state is identical.
    mphysical=D(0)
    for j in range(max(1,int(start/dx)),ceil(end/dx)+1):
        a=max(start,(j-1)*dx);b=min(end,j*dx)
        if a>=b:continue
        mm=D(0)
        if a<LA:mm+=interval_mass(a,min(LA,b),sum1)
        if b>LA:mm+=(b/max(a,LA)).ln()+D('1e-40')
        wt=1 if a<=eta*hi else max(D(0),(expv(-ar*(a-eta*hi))-rho)/(1-rho))+D('1e-40')
        mphysical+=wt*mm*(1+D(int(w[min(jmax,j)]))/Q)
    anchor=max(start,LA)
    if end>anchor:mphysical+=mark_discrepancy(anchor)*(1+D(int(w[min(jmax,ceil(end/dx))]))/Q)
    m0=min(m0,mphysical)
    # A positive square mark may be bounded in absolute cells irrespective of L-normalization.
    for j in range(max(1,int(start/dx)),ceil(end/dx)+1):
        a=max(start,(j-1)*dx);b=min(end,j*dx)
        if a>=b:continue
        weight=1 if a<=eta*hi else max(D(0),(expv(-ar*(a-eta*hi))-rho)/(1-rho))+D('1e-40')
        sq+=weight*interval_mass(a,b,sum1)*expv(-a)*(1+D(int(w[min(2*j,jmax)]))/Q)
    fin=P/(M*vlow)*(hi/(expv(eta*lo)-1)+hi/expv(lo)+D(4).ln()/expv(lo/2))
    value=1-D(int(x[0]))/Q-(m0+sq)/2-fin
    return ((value-guard(value))*D(10)**10).to_integral_value(rounding=ROUND_FLOOR)/D(10)**10
