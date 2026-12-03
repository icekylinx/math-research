"""Verify the compact GRH Chen inequality for 42.8328 <= log(N) <= 50.
One set of mathematical parameters, one q-block width, no input tables.
Usage: python finite_verify.py [--table] [--workers 3]. Requires NumPy.
"""
import argparse
from bisect import bisect_left, bisect_right
from decimal import Decimal as D, ROUND_CEILING, ROUND_FLOOR, getcontext
from functools import lru_cache
from math import isqrt
from multiprocessing import Pool

import numpy as np


getcontext().prec = 70
ZERO, ONE, HALF = D(0), D(1), D('.5')
BETA, ETA, LAMBDA = D('.09'), D('.334'), D('.115')
POWER, HEIGHT, SIGMA = D(5), D('.4'), D(2)/3
MASS, PEAK, C1, CP = D('.05'), D('.088889'), D('.101419'), D('.082')
PI_LO = D('3.14159265358979323846264338327950288419716939937510')
CUT, SCALE, PREFIX_SCALE = 25000, 2**30, 10**15
LOGCUT, RHO = D(CUT).ln(), (-POWER*HEIGHT).exp()
HARD = (3, 5, 7, 11)


def guard(x):
    return D('1e-42')*(1+abs(x))


def upfloat(x):
    return np.nextafter(float(x+guard(x)), np.inf)


def dnfloat(x):
    return np.nextafter(float(x-guard(x)), -np.inf)


def fu(x):
    return np.nextafter(x, np.inf)


def fd(x):
    return np.nextafter(x, -np.inf)


def ceil(x):
    return int(x.to_integral_value(rounding=ROUND_CEILING))


def floor(x):
    return int(x.to_integral_value(rounding=ROUND_FLOOR))


def primes(n):
    flags = bytearray([1])*(n+1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if flags[p]:
            flags[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p, flag in enumerate(flags) if flag]


PR = primes(CUT)
LP = {p:D(p).ln() for p in PR}
LOGLOW = np.asarray([dnfloat(LP[p]) for p in PR])
QPREMIUM = np.asarray([upfloat(D(p-1)/(p*(p-2))) if p>2 else 1 for p in PR])
MARK_PREFIX, ENERGY_PREFIX = [0], [0]
for p in PR:
    MARK_PREFIX.append(MARK_PREFIX[-1]+(PREFIX_SCALE+p-2)//(p-1))
    ENERGY_PREFIX.append(ENERGY_PREFIX[-1]+ceil(((-2*SIGMA*LP[p]).exp()+D('1e-42'))*PREFIX_SCALE))


def sieve_density(prime_set):
    v = ONE
    for p in prime_set:
        v *= D(p-2)/(p-1)
    return v


def discrepancy(logx):
    """Upper reciprocal-prime discrepancy on any interval starting at logx."""
    return (2*(-logx/2).exp()+D('.0000098'))/logx+(-logx).exp()


def mark_mass(a,b):
    """Exact 1/(p-1) prefix plus the logarithmic-integral continuation."""
    mass = ZERO
    if a<LOGCUT:
        left = a.exp()
        right = min(b,LOGCUT).exp()
        i = bisect_left(PR,ceil(left-guard(left)))
        j = bisect_right(PR,floor(right+guard(right)))
        mass += D(MARK_PREFIX[j]-MARK_PREFIX[i])/PREFIX_SCALE
    if b>LOGCUT:
        mass += (b/max(a,LOGCUT)).ln()
    return mass+guard(mass)


def mark_error(a):
    return discrepancy(a)+1/(a.exp()-1)+D('1e-40')


def direct(lo,hi,z):
    """Simultaneous upper and lower directed Buchstab recurrences."""
    den = 3000
    dx = lo/den
    last = ceil(D('.67')*den)
    t = [i*dx for i in range(last)]
    end = ETA*hi+HEIGHT
    sieved = [p for p in PR if 2<p<z]
    vlow = sieve_density(sieved)-D('1e-40')
    upper_wall = ceil((PEAK*hi/(MASS*vlow)+D('1e-38'))*SCALE)
    assert max(sieved)*upper_wall < 2**63 - upper_wall
    js = np.arange(last+1,dtype=np.int64)
    log_up = np.asarray([upfloat(x) for x in t])
    bases = np.asarray([upfloat(min(ZERO,x-lo/2).exp()) for x in t])
    radii = np.asarray([dnfloat(min(ETA*lo-LP[2],(lo-x-hi.ln())/2)) for x in t])
    cap = np.asarray([upfloat(1+PEAK/MASS*(1/hi+(x-lo).exp())) for x in t])
    high_d = np.arange(last) > den//2
    vh, log_hard, jensen = ONE, ZERO, ZERO
    for h,p in enumerate([None]+sieved):
        if p is not None:
            shift = ceil((LP[p]+guard(LP[p]))/dx)
            sup = np.minimum(last, js+shift)
            # Use both previous deficits before assigning the new ones.
            x,w = (np.minimum(SCALE,((p-1)*x+w[sup]+p-3)//(p-2)),
                   np.minimum(upper_wall,((p-1)*w+x[sup]+p-3)//(p-2)))
            vh *= D(p-2)/(p-1)
            log_hard += LP[p]/2
            jensen += LP[p]/(p-1)
        error = fu(fu(fu(bases*upfloat((D(2)**h)/MASS))*
                       fu(upfloat(C1)*fu(log_up+upfloat(log_hard))))+
                   upfloat(CP/MASS*(-lo/2).exp()))
        error[high_d] = 1e6
        # Both positive-sieve radius estimates are valid at every stage.
        radius_base = np.maximum(fd(dnfloat(vh)*radii),fd(radii-upfloat(jensen)))
        assert np.all(radius_base>0)
        upper = np.minimum(upfloat(PEAK/MASS*hi/vh),
                           np.minimum(fu(fu(upfloat(hi)*cap)/radius_base),fu(1+error)))
        X = np.r_[np.minimum(SCALE,np.ceil(fu(error*SCALE))).astype(np.int64),SCALE]
        W = np.r_[np.maximum(0,np.ceil(fu(fu(upper-1)*SCALE))).astype(np.int64),upper_wall]
        if h==0:
            x,w = X,W
        else:
            x,w = np.minimum(x,X),np.minimum(w,W)
    assert np.all(w[1:]>=w[:-1])
    mark,square = ZERO,ZERO
    start = D(z).ln()
    for j in range(max(1,floor(start/dx)),ceil(end/dx)+1):
        a,b = max(start,(j-1)*dx),min(end,j*dx)
        if a>=b:
            continue
        survival = ONE
        if a>ETA*hi:
            survival = max(ZERO,((-POWER*(a-ETA*hi)).exp()-RHO)/(1-RHO))+D('1e-40')
        mass = mark_mass(a,b)
        mark += survival*mass*(1+D(int(w[min(last,j)]))/SCALE)
        square_mass = mass+(mark_error(max(a,LOGCUT)) if b>LOGCUT else 0)
        square += survival*square_mass*(-a).exp()*(1+D(int(w[min(last,2*j)]))/SCALE)
    mark += mark_error(LOGCUT)*(1+D(int(w[min(last,ceil(end/dx))]))/SCALE)
    other = PEAK/(MASS*vlow)*(hi/((ETA*lo).exp()-1)+hi*(-lo).exp()+D(4).ln()*(-lo/2).exp())
    answer = 1-D(int(x[0]))/SCALE-(mark+square)/2-other
    return answer-guard(answer)


def logratio(n,e):
    """Upper log(1+n/e) by the positive atanh series and its tail."""
    n = np.maximum(n,0)
    z = fu(n/fd(2*e+n))
    z2 = fu(z*z)
    assert np.all(z2<.1)
    value = fu(fu(1./11)+fu(fu(z2/13)/fd(1-z2)))
    for j in (9,7,5,3,1):
        value = fu(fu(value*z2)+fu(1./j))
    return fu(fu(2*z)*value)


def cdf(x):
    return 6*x*x-8*x**3+3*x**4


def envelope_cdf(x,scale):
    """Integral of the two-prime transported W_B, divided by its mass."""
    a,b = 1/(3*scale),ONE/3
    if x<=a:
        return cdf(x*scale)/scale
    result = cdf(b)/scale+(D(16)/9)*(min(b,x)-a)
    if x>b:
        result += cdf(x)-cdf(b)
    return result


def ordinary(lo,hi,z,threshold,nv=96,nu=320):
    """Upper L/(MN) times the half-ordered ordinary mass, with q premium."""
    b = ETA*lo+threshold
    assert b>10 and hi-b-D(z).ln()<19*D(10).ln()
    delta = D('1.01')*((D('1.95')+D('3.9')/b+D('19.5')/(b*b))*(-b/2).exp()+b*(-b).exp())
    assert delta<D('.009') and D('1.01')*(-delta).exp()>1
    scale = (2*delta).exp()
    e = ETA+min((threshold-delta)/lo,(threshold-delta)/hi)
    ef = dnfloat(e)
    i0 = bisect_left(PR,z)
    xs = fd(LOGLOW[i0:]/upfloat(hi))
    weights = QPREMIUM[i0:]
    left,right = LOGCUT/hi,1-2*e
    tail_debit = ZERO
    if left<right:
        edges = [left+(right-left)*i/nu for i in range(nu+1)]
        xs = np.r_[xs,np.asarray([dnfloat(x) for x in edges[:-1]])]
        premium = ONE+ONE/(CUT-2)
        tail_weights = [upfloat(premium*(v/u).ln()) for u,v in zip(edges,edges[1:])]
        weights = np.r_[weights,np.asarray(tail_weights)]
        smax = 1-left
        tail_debit = premium*discrepancy(LOGCUT)*((smax-e)/e).ln()/smax
    subtotal,prev = ZERO,ZERO
    for j in range(1,nv+1):
        v = D(j)/nv
        mass = envelope_cdf(v,scale)
        w = 1+max(v.ln()/lo,v.ln()/hi)
        s = fu(upfloat(w)-xs)
        h = fu(s-fd(2*ef))
        hit = h>0
        kernel = fu(logratio(h[hit],ef)/s[hit])
        row = fu(np.sum(fu(kernel*weights[hit]))*(1+len(xs)*4e-16))
        subtotal += (mass-prev+D('1e-38'))*D.from_float(float(row))
        prev = mass
    return subtotal+tail_debit*envelope_cdf(ONE,scale)+guard(subtotal)


@lru_cache(maxsize=1)
def euler_value():
    """Euler series up to 997, plus an elementary Chebyshev tail."""
    d = SIGMA-HALF
    s0 = HALF+(d*(d+POWER)).sqrt()
    assert s0>1
    x = D(997)
    used = [p for p in PR if p<=x]
    theta = sum((LP[p] for p in used),ZERO)
    partial = sum((LP[p]/((s0*LP[p]).exp()-1) for p in used),ZERO)
    tail = (D(4).ln()*s0/(s0-1)*((1-s0)*x.ln()).exp()-
            theta*(-s0*x.ln()).exp())/(1-(-s0*x.ln()).exp())
    return s0,partial+tail+guard(tail)


def exterior(lo,hi):
    """A+B(log f+log(1+|t|/2)) bounds the normalized prime ramp."""
    d = SIGMA-HALF
    b = ETA*lo
    s0,euler = euler_value()
    c = POWER/(2*(s0-HALF))
    last = ceil((ETA*hi+HEIGHT)/LP[2]+D('1e-40'))
    pp = ZERO
    for k in range(2,last+1):
        t = b/k
        kappa = 1+t*t*(-t/2).exp()/(8*PI_LO) if t>=LP[599] else D(4).ln()
        pp += kappa*k*SIGMA/(k*SIGMA-1)*((ONE/k-HALF)*b).exp()
    pp += (LP[2]*(1+2/(last*SIGMA-1))/(1-(-SIGMA*LP[2]).exp())+
           POWER/(SIGMA*(SIGMA+POWER))+(1+POWER/SIGMA).ln()/2)*(-b/2).exp()
    base = c*(-PI_LO.ln()+((s0+1)/2).ln()+1/(3*s0*s0)+2*euler)+pp
    tau = (1+(-(POWER+d)*HEIGHT).exp())/(1-RHO)
    A,B = max(ZERO,base)*tau/b,c*tau/b
    return A+guard(A),B+guard(B)


@lru_cache(maxsize=1)
def mellin_moments():
    """Absolute Mellin-W_B moments of orders zero, one and two."""
    total = [ZERO,ZERO,ZERO]
    left,end = ZERO,D(512)
    while left<end:
        right = min(end,left+D('.005')*(1+left))
        den = ONE
        for j in (1,2,3):
            den *= left*left+(SIGMA+j)**2
        weight = D('1.2')*(right-left)/(PI_LO*den.sqrt())
        ell = (1+right/2).ln()
        total[0] += weight
        total[1] += weight*ell
        total[2] += weight*ell*ell
        left = right
    tail = D('1.2')/(PI_LO*end**2)
    moment = HALF
    for j in range(3):
        if j:
            moment = end.ln()**j/2+D(j)*moment/2
        total[j] += tail*moment
    return [x+guard(x) for x in total]


def qblocks(hi,z):
    """Unnormalized energy and same-residue spacing for log-blocks of width two."""
    left,top = D(z).ln(),(1-2*ETA)*hi
    while left<top:
        right = min(left+2,top)
        xa,xb = left.exp(),right.exp()
        energy = ZERO
        if left<LOGCUT:
            i = bisect_left(PR,ceil(xa-guard(xa)))
            j = bisect_right(PR,floor(xb+guard(xb)))
            energy += D(ENERGY_PREFIX[j]-ENERGY_PREFIX[i])/PREFIX_SCALE
        if right>LOGCUT:
            a = max(left,LOGCUT)
            edges = [a+(right-a)*i/20 for i in range(21)]
            k = 1-2*SIGMA
            energy += sum(((v/u).ln()*(k*u).exp() for u,v in zip(edges,edges[1:])),ZERO)
            energy += discrepancy(a)*(k*a).exp()
        norm = (energy+guard(energy)).sqrt()
        # floor((xb-xa)/(2m)) equals floor(floor((xb-xa)/2)/m).
        span = (xb-xa)/2
        yield upfloat(norm),floor(span+guard(xb))
        left = right


def switched_forms(lo,hi,z):
    """All-active principal factor and the uniform complete-character bill."""
    sa,sb = (LAMBDA*lo).exp(),(LAMBDA*hi).exp()
    assert sb+guard(sb)<min(D(CUT),(ETA*lo).exp())
    soft = [p for p in PR if HARD[-1]<p<ceil(sb+guard(sb))]
    first = [p for p in soft if p<ceil(sa-guard(sa))]
    vlo,vhi = [sum((ONE/(p-1) for p in ps),ZERO) for ps in (first,soft)]
    vhard = sieve_density(HARD)
    principal = vhard*(max(1-u+u*u/2 for u in (vlo,vhi))-
                       sum((ONE/(p-1)**2 for p in first),ZERO)/2)
    hardlogs = [ZERO]
    for p in HARD:
        hardlogs += [u+LP[p] for u in hardlogs]
    h0 = vhard*len(hardlogs)
    h1 = vhard*sum(hardlogs)
    h2 = vhard*sum(t*t for t in hardlogs)
    ds = [1]+soft+[p*q for i,p in enumerate(soft) for q in soft[i+1:]]
    moduli = np.asarray(ds,dtype=np.int64)
    ell = np.asarray([upfloat(D(m).ln()) for m in ds])
    A,B = exterior(lo,hi)
    j0,j1,j2 = mellin_moments()
    b0 = A*A*j0+2*A*B*j1+B*B*j2
    b1,b2 = 2*B*(A*j0+B*j1), B*B*j0
    constant = upfloat(b0*h0+b1*h1+b2*h2)
    linear = upfloat(b1*h0+2*b2*h1)
    quadratic = upfloat(b2*h0)
    costs = fu(constant+fu(fu(linear*ell)+fu(quadratic*fu(ell*ell))))
    norms = np.zeros(len(ds))
    for energy,span in qblocks(hi,z):
        norms = fu(norms+fu(energy*fu(np.sqrt(1+span//moduli))))
    amount = fu(np.sum(fu(norms*costs))*(1+len(ds)*4e-16))
    exponent = -HALF+(SIGMA-HALF)*(1-2*ETA)
    error = hi**2/2*(exponent*lo).exp()*D.from_float(float(amount))
    return principal+guard(principal),error+guard(error),len(ds)


def panels():
    """Only changes in the set p<N^.09, followed by equal subdivisions."""
    left,right = D('42.8328'),D(50)
    assert left<(D(4)*10**18).ln() and D(47)<(BETA*left).exp()<53
    transitions = [(left,48)]
    for p in PR:
        if left<LP[p]/BETA<right:
            transitions.append((LP[p]/BETA,p+1))
    transitions.append((right,None))
    assert len(transitions)==11
    tasks = []
    precision = D('1e-11')
    for (a,z),(b,next_z) in zip(transitions,transitions[1:]):
        local = []
        assert z-1 in LP
        if next_z is not None:
            assert PR[bisect_right(PR,z-1)]==next_z-1
        n = ceil((b-a)/D('.45')+D('1e-40'))
        for i in range(n):
            lo = a+(b-a)*i/n
            hi = a+(b-a)*(i+1)/n
            local.append(((lo-guard(lo)).quantize(precision,rounding=ROUND_FLOOR),
                          (hi+guard(hi)).quantize(precision,rounding=ROUND_CEILING),z))
        # Apply these certificates only after assigning L to its true cell (a,b].
        # At a prime boundary the cell on the left owns that point.
        assert local[0][0]<=a-guard(a) and local[-1][1]>=b+guard(b)
        assert all(row[2]==z for row in local)
        assert all(x[1]>=y[0] for x,y in zip(local,local[1:]))
        tasks.extend(local)
    assert len(tasks)==20
    return tasks


def evaluate(task):
    lo,hi,z = task
    A = direct(lo,hi,z)
    v = sieve_density(p for p in PR if 2<p<z)-D('1e-40')
    principal,error,nmod = switched_forms(lo,hi,z)
    ordinary_mass = ZERO
    slices = 12
    for j in range(slices):
        a,b = HEIGHT*j/slices, HEIGHT*(j+1)/slices
        prob = ((-POWER*a).exp()-(-POWER*b).exp())/(1-RHO)
        ordinary_mass += (prob+guard(prob))*ordinary(lo,hi,z,a)
    C = principal*ordinary_mass/(2*v)
    E = error/(2*MASS*lo*v)
    refund = C*(1+ONE/(z-2))*(hi/(D(z).ln()*(z-2))).exp()
    assert refund+guard(refund)<HALF
    unit = D('1e-10')
    A = (A-guard(A)).quantize(unit,rounding=ROUND_FLOOR)
    C = (C+guard(C)).quantize(unit,rounding=ROUND_CEILING)
    E = (E+guard(E)).quantize(unit,rounding=ROUND_CEILING)
    return lo,hi,z,A,C,E,A-C-E,nmod


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--table',action='store_true',help='print all whole-interval enclosures')
    parser.add_argument('--workers',type=int,default=1)
    args = parser.parse_args()
    assert __debug__ and len(PR)==2762 and args.workers>=1
    tasks = panels()
    if args.workers==1:
        rows = list(map(evaluate,tasks))
    else:
        with Pool(args.workers) as pool:
            rows = pool.map(evaluate,tasks)
    least = min(row[6] for row in rows)
    assert least>D('.003')
    if args.table:
        print('L0 L1 z_representative direct_lower principal_upper error_upper margin_lower soft_moduli')
        for row in rows:
            print(*row)
    print(f'PASS {len(rows)} intervals, {len(PR)} ordinary primes, '
          f'at most {max(row[7] for row in rows)} soft moduli, minimum margin {least}')


if __name__=='__main__':
    main()
