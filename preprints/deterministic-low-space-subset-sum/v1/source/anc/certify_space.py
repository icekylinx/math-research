"""Rational certificate for dense-layer top-block selection.

Python 3.10+, standard library only. All certificate checks use rational or
integer arithmetic. The accompanying note states the resource inequalities.
"""

from bisect import bisect_left
from dataclasses import dataclass, replace
from fractions import Fraction as F
from functools import cache
from math import isqrt
from pathlib import Path
from typing import ClassVar


Q = F(".54309")
EPS = F(".00000015")
MARGIN = EPS/2
ROUNDING = F(".0000000002")
HIGH_EDGE, EDGE, TOP_T, LOCAL_T = map(F, (
    ".0195", ".037", ".13872", ".11"
))
TAIL_RHO = F(18,25)
OWNER_RHO, OWNER_BAND, OWNER_QUOTA = F(29,32), F(".055"), F(".05936")
OWNER_THETA = HIGH_THETA = F(9,20)
RESERVE_MARGIN = F(".00012")
TOP_S, BIASED_INTERCEPT, BIASED_SLOPE, PLAIN_RHO = map(F, (
    ".415", ".626355", "2.75", ".81",
))
BIASED_RESERVE, BIASED_THETA = F(".06"), F(11,25)
HIGH_RHO, HIGH_S = F(".705"), F(".405")
HIGH_FLOOR = F(".430")
LAYER_DERIVATIVE = F(9,4)
JOINT_PAD = DOMAIN_PAD = F(".00000002")
ORDINARY_MODULUS = F(".47")
MODULUS, PRIME_DIVISOR = F(".53"), 1048576
PREP_BUDGET = F("1.5")-EPS-MODULUS/PRIME_DIVISOR
HALF, THREE_QUARTERS = F(1, 2), F(3, 4)
TAIL_MAX = THREE_QUARTERS-Q


def logarithm_bounds(z):
    """Dyadic bounds for log((1+z)/(1-z)), 0 <= z <= 1/3."""
    assert 0 <= z <= F(1,3)
    scale = 1 << 64
    def ceiling(a,b):
        return -((-a)//b)
    lo = z.numerator*scale//z.denominator
    hi = ceiling(z.numerator*scale,z.denominator)
    lo2,hi2 = lo*lo//scale,ceiling(hi*hi,scale)
    low=high=0
    degree = 1
    while True:
        low += 2*lo//degree
        high += ceiling(2*hi,degree)
        lo,hi = lo*lo2//scale,ceiling(hi*hi2,scale)
        degree += 2
        # The remaining geometric series has ratio at most 1/9.
        remainder = ceiling(9*hi,4*degree)
        if remainder <= 1:
            return F(low,scale),F(high+remainder,scale)


LN2_LO,LN2_HI = logarithm_bounds(F(1,3))


@cache
def entropy(p):
    if p in (0,1):
        return F(0),F(0)
    assert 0 < p < 1
    low=high=F(0)
    for weight in (p,1-p):
        power=0
        mantissa=weight
        while mantissa<1:
            power+=1
            mantissa*=2
        lo,hi = logarithm_bounds((mantissa-1)/(mantissa+1))
        low+=weight*(power-hi/LN2_LO)
        high+=weight*(power-lo/LN2_HI)
    return low,high


@cache
def endpoints(p, digits=12):
    lo, hi = entropy(p)
    precision = 10**digits
    floor = lo.numerator*precision // lo.denominator
    ceil = -((-hi.numerator*precision)//hi.denominator)
    return F(floor, precision), F(ceil, precision)


H_HALF = endpoints(F(1,4))[1]


def lower_decimal(x, digits=12):
    return -upper_decimal(-x,digits)


def upper_decimal(x, digits=12):
    precision = 10**digits
    return F(-((-x.numerator*precision)//x.denominator), precision)


@cache
def trace_constants(theta):
    _, log_upper = logarithm_bounds(theta / (4-theta))
    return (upper_decimal(log_upper/LN2_LO),
            upper_decimal(theta*(1-theta)/(2*LN2_LO*(2-theta)**2)))


def trace_loss(theta, density):
    """Upper trace loss per coordinate (coefficient times density)."""
    a, b = trace_constants(theta)
    return a*density + b*density*density/(1-density)


@cache
def deficit_bound(x, rho):
    """Greedy deletion gives x*rho^[log2(1+x)/x]."""
    if not x:
        return F(0)
    assert HALF <= rho <= 1
    log_step = logarithm_bounds(x/(2+x))[0]
    log_reduction = logarithm_bounds((1-rho)/(1+rho))[0]
    s = log_step*log_reduction/(x*LN2_HI)
    scale = 1 << 64
    argument = s.numerator*scale//s.denominator
    total = scale
    for k in range(11,0,-1):
        total = scale+(argument*total)//(scale*k)
    from rank_selector import select_bound
    return select_bound(x, rho, upper_decimal(x*scale/total), logarithm_bounds, LN2_LO, LN2_HI)


def owner_reserve(distance, owner_p):
    h_lo = endpoints(owner_p)[0]
    z = distance/(1-2*owner_p)
    return (1-OWNER_RHO)/2-z*OWNER_RHO*(1-h_lo-owner_p)-RESERVE_MARGIN


@dataclass(frozen=True)
class MixedPolicy:
    left: F
    right: F
    share: F
    width: F
    shell: F
    owner_p: F
    theta: ClassVar[F] = F(".4483")
    owner_band: ClassVar[F] = F(".100")
    shell_floor: ClassVar[F] = F(".25")

    @property
    def shell_band(self):
        return (HALF-self.shell_floor)*self.shell

    @property
    @cache
    def shell_contrast(self):
        lo = endpoints(self.shell*self.shell_floor)[0]
        hi = endpoints(self.shell*(1-self.shell_floor))[1]
        return upper_decimal((hi-lo)/(2*self.shell_band))

    @property
    def alpha(self):
        return self.share+(1-self.share)*self.shell

    @cache
    def loss_upper(self,x):
        a,b=mixed_trace_constants(self.alpha)
        deficit=deficit_bound(x,self.width)
        density=deficit/self.width
        return upper_decimal(deficit*(a+b*density/(1-density)))

    @property
    def owner_slope(self):
        h_lower=endpoints(self.owner_p)[0]
        return (1-h_lower-self.owner_p)/(1-2*self.owner_p)

    @cache
    def reserve_bounds(self,hi,t0,t1,z0,z1):
        rho = self.width
        loss_max = self.loss_upper(hi)
        def reserve(t,z):
            return ((1-rho)/2-rho*self.share*self.owner_slope*t
                    -rho*(1-self.share)*self.shell_contrast*z-RESERVE_MARGIN)
        radicand=(loss_max+JOINT_PAD)*rho*F(52,75)/2*(
            self.share*self.owner_slope**2+
            (1-self.share)*self.shell*self.shell_contrast**2)
        upper_lost=square_root_upper(radicand)
        lower=(1-rho)/2-upper_lost-RESERVE_MARGIN
        return (lower_decimal(max(lower,reserve(t1,z1))),
                upper_decimal(reserve(t0,z0)))



CENTRAL_LOCAL = tuple(map(F,(".80",".441995",".132928")))
PREPARATION_QUOTA_SHIFT = F(".00040")


def initial_quota(x):
    return CENTRAL_LOCAL[2]-F("1.20")*max(0,x-F(".010"))


def transition(x):
    return max(F(".01525"),x+F(".00155"))


@cache
def mixed_incidence_floor(policy, x_lo):
    """Uniform terminal floor with its quadratic reserve gain."""
    rho = policy.width
    gamma0=(1-rho)/2-RESERVE_MARGIN
    power=F(75,52)*(1-x_lo*(1+gamma0)/2)
    assert 1 <= power <= 2
    center=policy.shell/2
    owner_linear=power*x_lo*rho*policy.share
    shell_linear=power*x_lo*rho*(1-policy.share)*policy.shell_contrast
    owner_sq=F(5,4)*rho*policy.share/F(52,75)
    shell_sq=(rho*(1-policy.share)/(2*F(52,75)*center*(1-center)))
    penalty=owner_linear**2/(4*owner_sq)+shell_linear**2/(4*shell_sq)
    loss=policy.loss_upper(policy.right)+JOINT_PAD
    radicand=loss*rho*F(52,75)/2*(
        policy.share+(1-policy.share)*policy.shell*policy.shell_contrast**2)
    reserve_min=max(F(0),gamma0-square_root_upper(radicand))
    quadratic=x_lo*power*(power-1)*reserve_min**2/(2*(1+gamma0))
    strict=x_lo*(1+power*gamma0)+quadratic-DOMAIN_PAD-penalty
    assert strict < F(".09")
    return strict


def ordinary_reserve_incidence_floor(mode,x_lo,rho_lo,rho_hi):
    gamma0=(1-rho_hi)/2-RESERVE_MARGIN
    gamma_max=(1-rho_lo)/2-RESERVE_MARGIN
    k=F(75,52)*(1-x_lo*(1+gamma_max)/2)
    assert 1 <= k <= 2
    center=mode.shell/2
    linear=k*x_lo*LAYER_DERIVATIVE*rho_hi
    slope=rho_lo/(2*F(52,75)*center*(1-center))
    quadratic=x_lo*k*(k-1)*max(F(0),mode.min_reserve)**2/(2*(1+gamma_max))
    return x_lo*(1+k*gamma0)+quadratic-DOMAIN_PAD-linear*linear/(4*slope)


def central_rows():
    """Load the fixed mixed-top policy; verify its ranges separately."""
    path = Path(__file__).with_name("top_policy.tsv")
    rows = (line.split() for line in path.read_text(encoding="ascii").splitlines()
            if line and not line.startswith("#"))
    (left,) = map(F, next(rows))
    for row in rows:
        right, share, width, shell, quota = map(F, row)
        assert left < right
        yield MixedPolicy(left, right, share, width, shell, quota)
        left = right


@cache
def square_root_upper(x):
    scale=10**12
    n=-((-x.numerator*scale**2)//x.denominator)
    return F(isqrt(n)+1,scale)


@dataclass(frozen=True)
class Mode:
    name: str
    left: F
    right: F
    rho_start: F
    slope: F
    reserve: F
    theta: F
    distance_low: F = F(0)
    distance_high: F = F(0)
    reserve_upper: F = F(0)
    owner_p: F = F(0)
    shell: F = TOP_S
    layer_floor: F = F(1,4)
    half_y: F = F(0)
    movable_bonus: F = F(0)
    mix: MixedPolicy | None = None
    shell_distance_low: F = F(0)
    shell_distance_high: F = F(0)

    @property
    def owner(self):
        return self.owner_p > 0 and not self.mixed

    @property
    def mixed(self):
        return self.mix is not None

    def rho(self, x):
        return self.rho_start + (x-self.left)*self.slope if self.slope else self.rho_start

    @property
    @cache
    def max_reserve(self):
        if self.mixed:
            return self.reserve_bounds(self.right)[1]
        return max(self.reserve, self.reserve_upper)

    @property
    @cache
    def min_reserve(self):
        if self.mixed:
            return self.reserve_bounds(self.right)[0]
        return self.reserve

    @cache
    def reserve_bounds(self, hi):
        if not self.mixed:
            return self.reserve,self.max_reserve
        return self.mix.reserve_bounds(hi,self.distance_low,self.distance_high,
                                       self.shell_distance_low,self.shell_distance_high)

    def top_loss(self, x):
        rho = self.rho(x)
        loss = deficit_bound(x, rho)
        if self.owner:
            return loss-rho*2*self.distance_low**2/F(52, 75)
        phi = trace_constants(self.shell)
        return loss * (phi[0]+phi[1]*x/(1-x))

    @property
    @cache
    def y_max(self):
        return self.half_y or LOCAL_T+self.max_reserve

    @property
    def half_min(self):
        return self.half_y or LOCAL_T


def owner_modes():
    cuts = (0, 2, 3, 5, 7, 11, 19, 27, 31, 32)
    for lower, upper in zip(cuts, cuts[1:]):
        lo, hi = OWNER_BAND*lower/cuts[-1], OWNER_BAND*upper/cuts[-1]
        yield Mode("owner", F(0), X, OWNER_RHO, F(0),
                   owner_reserve(hi, OWNER_QUOTA), OWNER_THETA,
                   lo, hi, owner_reserve(lo, OWNER_QUOTA), OWNER_QUOTA)


def high_layer_bounds():
    delta = trace_loss(HIGH_S,deficit_bound(HIGH_EDGE,HIGH_RHO)/HIGH_RHO)
    mean = (endpoints(HIGH_FLOOR*HIGH_S)[0] +
            endpoints((1-HIGH_FLOOR)*HIGH_S)[0])/2
    return delta,mean


def high_modes():
    _,mean_h = high_layer_bounds()
    extra = (mean_h-HALF)*HIGH_RHO
    band = (HALF-HIGH_FLOOR)*HIGH_S
    def reserve(distance):
        return (1-HIGH_RHO)/2-LAYER_DERIVATIVE*HIGH_RHO*distance-RESERVE_MARGIN
    cuts = (0, 1, 2, 4, 6)
    for lower, upper in zip(cuts, cuts[1:]):
        lo, hi = band*lower/cuts[-1], band*upper/cuts[-1]
        yield Mode("biased high reserve",MIX_END,HIGH_EDGE,HIGH_RHO,F(0),reserve(hi),
                   HIGH_THETA,lo,hi,reserve(lo),shell=HIGH_S,layer_floor=F(1,3),
                   half_y=F(".09"),movable_bonus=extra)


@cache
def mixed_trace_constants(alpha):
    eta = alpha/(2-alpha)
    max_density = F(".02")
    z_max = (alpha-eta*max_density)/(1-max_density)
    assert 0 < alpha <= z_max < 1
    a = trace_constants(alpha)[0]
    variance=min(alpha*(1-alpha),z_max*(1-z_max))
    b = (alpha-eta)**2/(2*LN2_LO*variance)
    return a,upper_decimal(b)


def mixed_modes():
    for policy in MIX_POLICIES:
        yield Mode("mixed",policy.left,policy.right,policy.width,
                   F(0),F(0),policy.theta,F(0),policy.owner_band,
                   owner_p=policy.owner_p,shell=policy.shell,layer_floor=F(1,3),
                   half_y=F(".09"),mix=policy,shell_distance_high=policy.shell_band)



def modes():
    return tuple(owner_modes()) + tuple(mixed_modes()) + tuple(high_modes()) + (
    Mode("biased augmented", HIGH_EDGE, EDGE, BIASED_INTERCEPT+BIASED_SLOPE*HIGH_EDGE,
         BIASED_SLOPE, BIASED_RESERVE, BIASED_THETA),
    Mode("biased plain", EDGE, TOP_T, PLAIN_RHO, F(0), F(0), BIASED_THETA),
)


@cache
def local_constants(theta):
    h_lower, h_upper = endpoints(theta)
    h_local = endpoints(theta/2)[1]
    tau = 1-h_lower
    v = h_local-HALF
    e = 2*h_local-1-theta+tau
    r = theta+HALF-h_local-tau
    cap = (ORDINARY_MODULUS-EPS)/theta
    preparation_rate = h_upper+theta
    return v, e, r, tau, cap, preparation_rate


@cache
def top_constants(owner_p, shell, mix_share=F(0)):
    if mix_share:
        h_lo,h_hi = endpoints(owner_p)
        tau = (1-mix_share)*(1-endpoints(shell)[0])
        u = (1-mix_share)*(endpoints(shell/2)[1]-HALF)+mix_share*(h_hi+owner_p)/2
        ell = (1-mix_share)*shell+mix_share*h_lo
        d = ell-u-tau
        return d,d-u/2,u/4,tau
    if owner_p:
        h_lo, h_hi = endpoints(owner_p)
        return (h_lo-owner_p)/2, (h_lo-3*owner_p)/4, (h_hi+owner_p)/8, F(0)
    h = endpoints(shell/2)[1]
    tau = 1-endpoints(shell)[0]
    return HALF+shell-h-tau, THREE_QUARTERS+shell-3*h/2-tau, (h-HALF)/4, tau


POWER = F(5,16)
LOW_Y_CUT = F(".011")
LOW_Y_POWER = F(".435")
PAGING = F(2,3)
DELTA_MAX = F(".030")
LARGEST_LEAF = F(".605")


def extraction_power(mode):
    if mode.mixed:
        return F(3,8)
    return F(19,50) if mode.half_y else POWER


def effective_width(w, cap, power):
    x = 1-min(1, cap/w)
    return w/(1-power*x-power*(1-power)*x*x/2)


@dataclass(frozen=True)
class Local:
    rates: tuple
    trace: tuple
    share: F = F(0)
    theta: F = F(0)
    quota: F = F(0)
    image: F = F(0)

    def loss(self, density):
        a,b = self.trace
        return a*density+b*density*density/(1-density)

    @property
    def preparation_discount(self):
        if not self.share:
            return F(1)
        noise = 1-2*self.quota
        return (1-noise*noise)/(1+noise*noise)

    def preparation_rate(self, loss):
        return self.rates[-1]-self.preparation_discount*loss

    def preparation_cap(self, loss):
        return PREP_BUDGET/self.preparation_rate(loss)

    def extraction_cap(self, w, y, power):
        cap=self.rates[-2]
        width = lower_decimal(effective_width(w,cap,power))
        return min(cap,upper_decimal(self.preparation_cap(self.loss(y/width))))


@cache
def ordinary_local(theta):
    return Local(local_constants(theta), trace_constants(theta))


HYBRID_LIMIT = F(".025")


@cache
def mixed_local(share,theta,quota):
    other = 1-share
    h0,h1 = endpoints(theta)
    hp0,hp1 = endpoints(quota)
    v = other*(endpoints(theta/2)[1]-HALF) + share*(hp1+quota)/2
    image_lo,image_hi = other*theta+share*hp0,other*theta+share*hp1
    tau = other*(1-h0)
    e = 2*v-image_lo+tau
    rate = other*(h1+theta)+share*(1+hp1)
    alpha = other*theta+share
    cap = min((MODULUS-EPS)/image_hi,2*(Q-EPS)/alpha)
    cap = min(cap, PREP_BUDGET/(endpoints(alpha)[1]+alpha))
    rates = (v,e,v-e,tau,cap,rate)
    trace = joint_trace(alpha,HYBRID_LIMIT)
    return Local(rates,trace,share,theta,quota,image_hi)


@cache
def joint_trace(fraction, max_density):
    eta = fraction/(2-fraction)
    z = (fraction-eta*max_density)/(1-max_density)
    assert 0 < fraction <= z < 1
    variance = min(fraction*(1-fraction),z*(1-z))
    quadratic = (fraction-eta)**2/(2*LN2_LO*variance)
    return trace_constants(fraction)[0],upper_decimal(quadratic)


def valid_mixed(mode, local, f, rho, g_lo, g_hi, y_hi, power, *, fixed_width=False):
    v,e,r,tau,cap,rate = local.rates
    a,b = local.trace
    share,theta,quota = local.share,local.theta,local.quota
    image = local.image
    w_lo,w_hi = 1+g_lo,1+g_hi
    extraction_cap = local.extraction_cap(w_lo,y_hi,power)
    sigma = min(extraction_cap,w_hi)
    density = y_hi/lower_decimal(effective_width(w_lo,extraction_cap,power))
    loss = local.loss(density)
    hp = endpoints(quota)[0]
    floor = F(1,4) if mode.owner else F(".27")
    band = F(".17") if mode.owner else F(".15")
    contrast = (1-share)*(endpoints((1-floor)*theta)[1]-
                          endpoints(floor*theta)[0])
    contrast += 2*share*band*(1-hp-quota)/(1-2*quota)
    leaf = F(3,8)+f*rho+v*sigma/2
    delta = PAGING*max(0,leaf-Q)
    if mode.owner and not fixed_width:
        rho = OWNER_RHO
        min_cap = min(cap,local.preparation_cap(F(0)))
        width = effective_width(w_hi,min_cap,power)
        if rho*rho-1+a*min(w_lo,min_cap)/width<=MARGIN:
            return False
        discount = local.preparation_discount
        prep_slope = PREP_BUDGET*(rate-discount*r)/(rate*rate)
        if rho*rho-1+prep_slope*a/width<=MARGIN:
            return False
        if (1-PAGING/2)*v*rho*rho<=e+local.loss(X/effective_width(w_lo,extraction_cap,power))+MARGIN:
            return False
    ordinary = 1-share
    alpha = ordinary*theta+share
    # High parts of the owner XOR transform are replayed when necessary.
    selection_cost = (ordinary*endpoints(theta)[1]+alpha+2*loss)*sigma+max(0,share*sigma-Q)
    if selection_cost >= PREP_BUDGET:
        return False
    top_leaf = F(0)
    if mode.mixed:
        top = mode.mix
        t,s = top.shell_floor,top.shell
        mean_shell = (endpoints(t*s)[0]+endpoints((1-t)*s)[0])/2
        lower_owner = (endpoints(top.owner_p)[0]+top.owner_p)/2
        top_leaf = mode.rho(mode.left)*((1-top.share)*(mean_shell-HALF)+top.share*lower_owner)/4
    elif mode.owner:
        top_leaf = rho*(endpoints(mode.owner_p)[0]+mode.owner_p)/8
    discount = local.preparation_discount
    # Mixed composition curvature follows from these shared rational bounds.
    return all((
        HALF <= share < 1 and 0 < theta < HALF and 0 < quota <= F(1,4),
        0 < e < v < HALF and r-loss > v*PAGING/2+MARGIN,
        0 < discount <= HALF and rate >= 1,
        logarithm_bounds(quota/(1-quota))[1] < 1,
        (loss+MARGIN)*LN2_HI < share/20,
        0 < band < HALF-quota and 1-hp-quota > 0,
        loss+MARGIN < share*2*band**2/F(52,75),
        2*loss+MARGIN < share*hp,
        loss+MARGIN < (1-share)*theta*(1-endpoints(floor)[1]),
        sigma*contrast < HALF+mode.movable_bonus-g_hi-MARGIN,
        sigma*(tau+loss) < F(".085") and delta < DELTA_MAX,
        leaf+delta/2 < LARGEST_LEAF,
        (F(3,2)-tau*sigma-y_hi)/2-delta > MODULUS+max(0,LARGEST_LEAF-Q)+EPS,
        F(3,4)+2*top_leaf+(v-image)*sigma > Q+MARGIN,
        F(3,8)+top_leaf+(v/2-image)*sigma > delta/2+MARGIN,
    ))


OWNER_LOCAL = tuple(map(F,(".70",".43142",".11885")))
OWNER_LOCAL_CUTOFF = F(".0105")
OWNER_Y_BREAKS = tuple(map(F,(".0065",".0075",".0085",".0095")))
OWNER_LOCAL_OPTIONS = tuple(tuple(map(F, values)) for values in (
    (".725",".433",".12035"),
    (".725",".433",".12000"),
    (".725",".433",".11935"),
    (".70",".437",".11810"),
    (".70",".437",".11750"),
    (".70",".433",".11700"),
    (".70",".433",".11640"),
))


@cache
def quota_partition(mode):
    mid = (mode.left+mode.right)/2
    last = transition(mid)
    left = mode.left
    step = F(".00012") if F(".00685")<=left<F(".0088") else F(".00015")
    result = []
    while left<last:
        right=min(last,left+step)
        p=(initial_quota(mid)-PREPARATION_QUOTA_SHIFT
           -F("1.32")*max(0,(left+right)/2-mid))
        result.append((left,right,lower_decimal(p,9)))
        step=min(F(".00115"),3*step/2)
        left=right
    return tuple(result)


@cache
def central_alternative_parameters(policy, y_lo, y_hi):
    """A fixed rational menu around midpoint matches of the raw and scan caps."""
    x=(policy.left+policy.right)/2
    y=(y_lo+y_hi)/2
    rho=policy.width
    d=top_constants(policy.owner_p,policy.shell,policy.share)[0]
    raw=d*rho-policy.loss_upper(x)-EPS
    w=1+(1-rho)/2-RESERVE_MARGIN
    power=F(75,52)*(1-y/(2*w))-1
    lo,hi=F(".09"),F(".17")
    result=[]
    for share,theta in (
        (F(".70"),F(".441")), (F(".75"),F(".441")), (F(".80"),F(".441")),
        (F(".85"),F(".441")), (F(".875"),F(".445")), (F(".65"),F(".441")),
    ):
        p=F(".13")
        for _ in range(4):
            local=mixed_local(share,theta,p)
            e,cap=local.rates[1],local.rates[4]
            extraction=local.extraction_cap(w,y,power)
            P=local.loss(y/effective_width(w,extraction,power))
            size=min(w,cap,local.preparation_cap(P))
            p=lower_decimal(max(lo,min(hi,p+(raw/size-e-P)/share)),6)
        for offset in (F(0),F("-.00016"),F(".00016"),F("-.00035"),F(".00035")):
            result.append((share,theta,max(lo,min(hi,p+offset))))
    return tuple(result)


def hybrid_parameters(mode,low,high):
    if mode.owner and high<=OWNER_LOCAL_CUTOFF:
        yield OWNER_LOCAL
        yield from OWNER_LOCAL_OPTIONS
    if mode.mixed:
        for left,right,p in quota_partition(mode):
            if left<=low and high<=right:
                yield (*CENTRAL_LOCAL[:2],p)
                yield from central_alternative_parameters(mode.mix,left,right)
                return


def quota_bands(mode,lo):
    partition=quota_partition(mode)
    result=[(max(lo,a),b,F(3,8)) for a,b,_ in partition if b>lo]
    result.append((max(lo,partition[-1][1]),mode.y_max,F(3,8)))
    return tuple(result)


@cache
def minimum_local_deficiency(lo,reserve):
    """One rational floor for every positive-reserve mode, without a density split."""
    if reserve<=0:
        return lo
    w=1+reserve
    power=F(75,52)*(1-lo*w/2)
    assert 1 <= power <= 2
    gain=1+power*reserve+power*(power-1)*reserve**2/(2*w)
    assert gain <= w*w
    from rank_selector import parameters
    slope, curvature = parameters(1/w, logarithm_bounds, LN2_LO, LN2_HI)
    rank_floor = slope*lo-curvature*lo*lo/w

    if lo <= F('.012'):
        z_floor = F(2,5)
        rank_floor += z_floor*w*lo**2/(2*LN2_HI*(1-z_floor*w))
    return max(lo,lo*gain-DOMAIN_PAD,rank_floor-DOMAIN_PAD)



TERTIARY_GRID = tuple(F(i,2000) for i in range(10,301))


@cache
def tertiary_entropy_grid():
    """Lower entropy chords give a certified upper bound on the inverse."""
    values = tuple(endpoints(p)[0] for p in TERTIARY_GRID)
    assert all(a < b for a,b in zip(values,values[1:]))
    return values


@cache
def tertiary_inverse_upper(value):
    values = tertiary_entropy_grid()
    if not 0 < value < values[-1]:
        return None
    index = bisect_left(values,value)
    if index == 0:
        return TERTIARY_GRID[0]
    fraction = (value-values[index-1])/(values[index]-values[index-1])
    return upper_decimal(TERTIARY_GRID[index-1]+fraction/2000,9)


def check_tertiary(mode,f,rho_hi,raw_num,base,g_lo,g_hi,leaf_saving,
                   y_lo,y_hi,power,local):
    if not local.share or y_hi>HYBRID_LIMIT:
        return False
    v,e,r,tau,cap,prep=local.rates
    wlo,whi=1+g_lo,1+g_hi
    k0=local.extraction_cap(wlo,y_hi,power)
    width=lower_decimal(effective_width(wlo,k0,power))
    P=local.loss(y_hi/width)
    if raw_num<=0 or P>=r:
        return False
    sigma=lower_decimal(min(wlo,cap,PREP_BUDGET/prep,raw_num/(e+P)),10)
    if sigma<=0: return False
    # Fixed-width extraction is no worse than the upper-cap deficiency above.
    D=P*sigma
    leaf=F(3,8)+f*rho_hi+v*sigma/2-leaf_saving
    restart=base-y_lo-(r-P)*sigma
    owner=local.share*sigma
    atom=whi-sigma
    if atom>=Q-EPS:
        return False
    # Refine the prechosen local distance band; all true support patterns retain
    # polynomially dense good owner charts under this strict tail inequality.
    band=square_root_upper((P+F('.000002'))*LN2_HI/(2*local.share))+F('.000002')
    if band>=F('.15'): return False
    smin=owner*(HALF-band/(1-2*local.quota))
    smax=owner-smin
    if smin<=0 or smax>=Q-EPS:
        return False
    h3=endpoints(F('.15'))[1]
    assert h3+F('.15')<1
    if D/smin >= 2*F('.13')**2/LN2_HI-F('.000001'):
        return False
    if smax*h3 >= sigma*(local.image-P)-F('.000001'):
        return False
    if max(F('1.5')*smax+2*D,(1+2*h3)*smax+D)+F('.085')+F('.06') >= PREP_BUDGET:
        return False
    # Uniform allocation and atom guards. These deliberately overbound all
    # smaller-quota/stronger-credit cases in the angle boxes below.
    shiftmax=F('.045')
    floor=F(1,4) if mode.owner else F('.27')
    contrast=(1-local.share)*(endpoints((1-floor)*local.theta)[1]-endpoints(floor*local.theta)[0])
    contrast+=2*local.share*band*(1-endpoints(local.quota)[0]-local.quota)/(1-2*local.quota)
    movable=HALF+mode.movable_bonus-g_hi
    if max(sigma*contrast,atom)+2*shiftmax >= movable-MARGIN:
        return False
    bmin=(F('1.5')-tau*sigma-y_hi)/2-shiftmax
    if bmin-smax-atom <= max(atom,F('.26')*smax)+MARGIN:
        return False
    if max(atom,(leaf+shiftmax/2+(h3+F('.15'))*smax/2)/2)+D >=Q-EPS:
        return False
    # The nominal uncompressed analytic scan envelope pays starts. This is
    # not a lower bound on the actual filtered child cardinality. Pure lifts
    # separately use the actual-domain minimum bmin and direct hist budget.
    top_leaf=F(0)
    if mode.mixed:
        top_policy=mode.mix
        tt,ss=top_policy.shell_floor,top_policy.shell
        mean_shell=(endpoints(tt*ss)[0]+endpoints((1-tt)*ss)[0])/2
        own_lower=(endpoints(top_policy.owner_p)[0]+top_policy.owner_p)/2
        top_leaf=mode.rho(mode.left)*((1-top_policy.share)*(mean_shell-HALF)+top_policy.share*own_lower)/4
    elif mode.owner:
        top_leaf=OWNER_RHO*(endpoints(mode.owner_p)[0]+mode.owner_p)/8
    vlo=(1-local.share)*(endpoints(local.theta/2)[0]-HALF)+local.share*(endpoints(local.quota)[0]+local.quota)/2
    if F(3,4)+2*top_leaf+(vlo-local.image)*sigma-shiftmax <= max(Q,MODULUS+D)+MARGIN:
        return False
    if 2*MODULUS+D+F('.085')+F('.06') >= PREP_BUDGET:
        return False
    if bmin <= MODULUS+2*shiftmax+MARGIN:
        return False
    top=F(0)
    step=F('.0025')
    while top<band:
        end=min(band,top+step)
        credit=2*owner*top*top/LN2_HI
        budget=Q-MARGIN-restart+credit
        if budget<=0: return False
        # Original paging is also available with the local owner-angle credit.
        if restart-credit+PAGING*max(0,leaf-Q)<Q-MARGIN:
            top=end; continue
        smaller=owner*(HALF-end/(1-2*local.quota))
        larger=owner-smaller
        need=2*(leaf-Q)+budget+F('.000002')
        p1=tertiary_inverse_upper((need+D)/smaller)
        p2=tertiary_inverse_upper(need/larger)
        if p1 is None or p2 is None: return False
        cbar=(D+p1*smaller+p2*larger)/2+owner/F(200000)
        if cbar>=min(budget,shiftmax)-F('.000001'):
            return False
        top=end
    return True


def check_interval(mode, lo, hi):
    """Certify all local densities for this range of top deficiencies."""
    d, a, f, tau0 = top_constants(mode.owner_p,mode.shell,mode.mix.share if mode.mixed else F(0))
    rho_lo, rho_hi = mode.rho(lo), mode.rho(hi)
    raw_saving = F(0)
    leaf_saving = F(0)
    restart_saving = F(0)
    if mode.mixed:
        policy=mode.mix
        loss=policy.loss_upper(hi)
        owner_credit=policy.share*rho_lo*2*mode.distance_low**2/F(52,75)
        shell_floor=(1-policy.share)*rho_lo*2*mode.shell_distance_low**2/F(52,75)
        if owner_credit+shell_floor/policy.shell > loss+JOINT_PAD:
            return True
        center=policy.shell/2
        # Jensen applied to x -> [x(1-x)]^{-1} gives the central
        # curvature lower bound on h(center)-mean(h(center±t)).
        shell_credit=shell_floor/(4*center*(1-center))
        leaf_saving=shell_credit/4
        raw_saving=owner_credit+shell_credit
        restart_saving = owner_credit+3*shell_credit/2
    else:
        loss = mode.top_loss(hi)
        if mode.half_y:
            center=mode.shell/2
            credit=rho_lo*mode.distance_low**2/(2*F(52,75)*center*(1-center))
            raw_saving,leaf_saving,restart_saving=credit,credit/4,3*credit/2
    raw_top = d*rho_lo-loss
    ordinary_top = THREE_QUARTERS-a*rho_lo+loss
    raw_num = lower_decimal(raw_top+raw_saving-EPS)
    base = upper_decimal(ordinary_top-restart_saving)
    incidence_floor = lo
    if mode.mixed:
        incidence_floor = mixed_incidence_floor(mode.mix,lo)
    elif mode.half_y:
        incidence_floor = ordinary_reserve_incidence_floor(mode,lo,rho_lo,rho_hi)
    if not mode.owner and tau0*rho_hi/2+loss-incidence_floor >= -MARGIN:
        return False
    if -raw_num-EPS+H_HALF-THREE_QUARTERS >= -MARGIN:
        return False
    if base-(1-H_HALF)/2-max(lo, mode.half_min) >= Q-MARGIN:
        return False
    if max(HALF, F(3, 8)+f*rho_hi+(H_HALF-HALF)/4) >= Q-EPS:
        return False
    if lo > mode.half_min:
        return True

    lower_reserve,upper_reserve = mode.reserve_bounds(hi)
    y_low = minimum_local_deficiency(lo,lower_reserve)
    if mode.mixed:
        bands=tuple((a,b,max(power,F(75,52)*(1-b/(2*(1+lower_reserve)))-1))
                    for a,b,power in quota_bands(mode,y_low))
    else:
        bands = ((y_low,mode.y_max,extraction_power(mode)),)
        if (mode.half_y or mode.owner) and y_low < LOW_Y_CUT:
            low_power = F(".434") if mode.owner else LOW_Y_POWER
            split = min(LOW_Y_CUT,y_low+F(".00012"))
            bands = ((y_low,split,low_power),)
            if split < LOW_Y_CUT:
                bands += ((split,LOW_Y_CUT,low_power),)
            bands += ((LOW_Y_CUT,mode.y_max,extraction_power(mode)),)
        for cut in (*OWNER_Y_BREAKS,OWNER_LOCAL_CUTOFF) if mode.owner else ():
            bands=tuple((a_,b_,power) for a,b,power in bands
                        for a_,b_ in ((a,min(b,cut)),(max(a,cut),b)) if a_<b_)
    bands=tuple((aa,bb,power) for left,right,power in bands
                for aa,bb in ((left,min(right,HYBRID_LIMIT)),(max(left,HYBRID_LIMIT),right))
                if aa<bb or left==right==aa==bb)
    refined=[]
    for left,right,power in bands:
        if right<=HYBRID_LIMIT and right-left>F('.00025'):
            while left<right:
                end=min(right,left+F('.00025'))
                refined.append((left,end,power));left=end
        else: refined.append((left,right,power))
    bands=list(refined)
    common = (mode, d, a, f, rho_hi, raw_num, base, restart_saving-raw_saving,
              lower_reserve, upper_reserve, leaf_saving)
    ordinary = ordinary_local(mode.theta)
    for low,high,power in bands:
        def choices():
            yield ordinary
            if high <= HYBRID_LIMIT:
                for share,theta,quota in hybrid_parameters(mode,low,high):
                    local = mixed_local(share,theta,quota)
                    if valid_mixed(mode, local, f, rho_hi, lower_reserve, upper_reserve,
                                   high, power):
                        yield local

        for local in choices():
            if mode.mixed and check_mixed_analytic(
                mode,lo,hi,d,a,f,rho_lo,rho_hi,raw_num,base,restart_saving-raw_saving,
                lower_reserve,upper_reserve,leaf_saving,low,high,power,local):
                break
            if check_strict(*common,low,high,power,local):
                break
            if check_tertiary(mode,f,rho_hi,raw_num,base,lower_reserve,
                              upper_reserve,leaf_saving,low,high,power,local):
                break
        else:
            passed=False
            if high<=HYBRID_LIMIT:
                extra=central_alternative_parameters(mode.mix,low,high) if mode.mixed else ()
                for lam,theta,p in (*extra,*OWNER_LOCAL_OPTIONS,OWNER_LOCAL,
                    (F('.8'),F('.441995'),F('.13')),
                    (F('.8'),F('.441995'),F('.125')),
                    (F('.8'),F('.441995'),F('.12')),
                    (F('.75'),F('.441'),F('.115')),
                    (F('.75'),F('.441'),F('.11'))):
                    local=mixed_local(lam,theta,p)
                    if valid_mixed(mode,local,f,rho_hi,lower_reserve,upper_reserve,high,power,fixed_width=True) and check_tertiary(mode,f,rho_hi,raw_num,base,lower_reserve,upper_reserve,leaf_saving,low,high,power,local):
                        passed=True;break
            if not passed:
                if (mode.mixed and mode.left >= F('.01057') and
                    F('.000012') < high-low <= F('.000251') and high <= HYBRID_LIMIT):
                    mid=(low+high)/2
                    bands.extend(((low,mid,power),(mid,high,power)))
                else:
                    return False
    return True


def maximum_quadratic_gain(linear, curvature, width):
    """Maximum of linear*t - curvature*t² on 0 <= t <= width."""
    assert curvature > 0 and width >= 0
    if linear <= 0:
        return F(0)
    if linear >= 2*curvature*width:
        return width*(linear-curvature*width)
    return linear*linear/(4*curvature)


def positive_affine_product(left, right, surplus):
    """Check a product of affine functions, given their two endpoint values."""
    left0, left1 = left
    right0, right1 = right
    lower_endpoint = left0*right0 + surplus
    upper_endpoint = left1*right1 + surplus
    if min(lower_endpoint, upper_endpoint) <= 0:
        return False
    curvature = (left1-left0)*(right1-right0)
    excess = curvature-lower_endpoint-upper_endpoint
    return excess <= 0 or excess*excess < 4*lower_endpoint*upper_endpoint


def check_mixed_analytic(mode,x_lo,x_hi,d,a,f,rho_lo,rho_hi,raw_num,base,
                         layer_saving,g_lo,g_hi,leaf_saving,y_lo,y_hi,power,local):
    V,E,R,_,CAP,S=local.rates
    w_lo=1+g_lo
    w_hi=1+g_hi
    if w_lo<1:
        return False
    k0=local.extraction_cap(w_lo,y_hi,power)
    width=lower_decimal(effective_width(w_lo,k0,power))
    p_coeff,b_coeff=local.trace
    P_max=local.loss(y_hi/width)
    if raw_num<=0 or P_max>=R:
        return False
    core_min=min(w_lo,CAP,PREP_BUDGET/S,raw_num/(E+P_max))
    delta=PAGING*max(0,F(3,8)+f*rho_hi+V*core_min/2-leaf_saving-Q)
    if w_hi-core_min >= Q-EPS or core_min<=HALF+2*g_hi+2*delta+MARGIN:
        return False
    policy=mode.mix
    t0,z0=mode.distance_low,mode.shell_distance_low
    g0,_=policy.reserve_bounds(x_hi,t0,t0,z0,z0)
    w0=1+g0
    width0=lower_decimal(effective_width(w0,k0,power))
    owner_c=2*policy.share*rho_lo/F(52,75)
    center=policy.shell/2
    shell_c=(1-policy.share)*rho_lo/(2*F(52,75)*center*(1-center))
    c_o=policy.share*rho_hi*policy.owner_slope
    c_s=(1-policy.share)*rho_hi*policy.shell_contrast
    t_width = mode.distance_high-t0
    z_width = mode.shell_distance_high-z0
    delta_max = c_o*t_width+c_s*z_width
    # If t=1-K/w, the derivative of (1-a*t-a*(1-a)*t*t/2)/w
    # has absolute value at most (1+a)/w**2, including the w<=K branch.
    density_max = y_hi/w_lo
    lipschitz = (1+power)/w_lo**2 * (
        p_coeff + b_coeff*density_max*(2-density_max)/(1-density_max)**2
    )
    q_limit=Q-MARGIN
    for j in (F(0),PAGING):
        rj=R-j*V/2
        assert rj>0
        center_Q=base+j*(F(3,8)+f*rho_hi-leaf_saving-Q)
        wo = owner_c
        ws = (F(3,2)+j/4)*shell_c
        def complete(linear, ao=wo, ass=ws):
            first = maximum_quadratic_gain(linear*c_o-2*ao*t0, ao, t_width)
            second = maximum_quadratic_gain(linear*c_s-2*ass*z0, ass, z_width)
            return first+second
        # If the width cap is active, w is at most the modulus and budget caps.
        # Then w*P=a*y+b*y²/(w-y), regardless of the extraction power.
        min_delta=max(0,w0-min(CAP,local.preparation_cap(P_max)))
        width_cross=rj+b_coeff*y_hi*y_hi/(w_lo-y_hi)**2
        if min_delta<=delta_max:
            parameter=c_o*c_o/wo+c_s*c_s/ws
            vertex=min(delta_max,max(min_delta,width_cross*parameter/2))
            width_bonus=min(complete(width_cross),width_cross*vertex-vertex**2/parameter)
        discount=local.preparation_discount
        prep_derivative=PREP_BUDGET*(S-discount*rj)/local.preparation_rate(P_max)**2
        raw_scale=(1-j/2)*V
        raw_derivative=raw_scale*raw_num/(E+local.loss(y_lo/width0))**2
        raw_discount=raw_scale/(E+P_max)
        raw_top=THREE_QUARTERS+(d-a)*rho_hi-EPS+(center_Q-base)-layer_saving
        vals=[]
        for y in (y_lo,y_hi):
            P0=local.loss(y/width0)
            if min_delta<=delta_max:
                upper=center_Q-y-rj*w0+p_coeff*y+b_coeff*y*y/(w0-y)+width_bonus
                if upper>=q_limit:
                    return False
            upper=center_Q-y-(rj-P0)*CAP+complete(CAP*lipschitz*y)
            if upper>=q_limit:
                return False
            upper=center_Q-y-(rj-P0)*local.preparation_cap(P0)+complete(prep_derivative*lipschitz*y)
            if upper>=q_limit:
                return False
            raw_bonus=complete(raw_derivative*lipschitz*y,raw_discount*owner_c,
                               (raw_discount+HALF+j/4)*shell_c)
            vals.append((P0,raw_bonus))
        # Use secant upper bounds for P0 and the increasing convex raw bonus.
        P_lo,H_lo=vals[0]
        P_hi,H_hi=vals[1]
        limits = (q_limit-raw_top+y_lo-H_lo, q_limit-raw_top+y_hi-H_hi)
        if not positive_affine_product(limits, (E+P_lo, E+P_hi), raw_scale*raw_num):
            return False
    return True


def check_strict(mode,d,a,f,rho_hi,raw_num,base,layer_saving,
                 lower_reserve,upper_reserve,leaf_saving,y_lo,y_hi,power,local):
    V, E, R, _, CAP, prep_rate = local.rates
    w = 1+lower_reserve
    k0 = local.extraction_cap(w,y_hi,power)
    width = lower_decimal(effective_width(w,k0,power))
    ell_loss_hi = local.loss( y_hi/width)
    cap = min(w, CAP)
    cap_hi = min(1+upper_reserve, CAP)
    if not (raw_num > 0 and 0 <= ell_loss_hi < R):
        return False
    assert prep_rate > max(ell_loss_hi,R)
    smallest_core = min(cap, PREP_BUDGET/prep_rate, raw_num/(E+ell_loss_hi))
    max_bias = PAGING*max(0,F(3,8)+f*rho_hi+V*smallest_core/2-leaf_saving-Q)
    if 1+upper_reserve-smallest_core >= Q-EPS:
        return False
    if smallest_core <= HALF-mode.movable_bonus+2*upper_reserve+2*max_bias+MARGIN:
        return False

    # Check every core cap for the ordinary and paged restart terms.
    q_limit = Q-MARGIN
    for paging in (F(0), PAGING):
        shift = paging*(F(3,8)+f*rho_hi-leaf_saving-Q)
        rate = R-paging*V/2
        for y in (y_lo,y_hi):
            loss_y = local.loss(y/width)
            width_cap = cap if rate >= loss_y else cap_hi
            for size in (width_cap,local.preparation_cap(loss_y)):
                if base+shift-y-(rate-loss_y)*size >= q_limit:
                    return False
        adjusted = q_limit-(THREE_QUARTERS+(d-a)*rho_hi-EPS+shift-layer_saving)
        scale = (E+rate)*raw_num
        p_lo = local.loss(y_lo/width)
        p_hi = local.loss(y_hi/width)
        if not positive_affine_product(
                (adjusted+y_lo,adjusted+y_hi), (E+p_lo,E+p_hi), scale):
            return False
    return True


def restrict_mixed_angles(mode, lo, hi):
    """Intersect the angular box with bounds from the eligibility ellipse."""
    policy = mode.mix
    loss = policy.loss_upper(hi) + JOINT_PAD
    scale = 2*policy.width/F(52,75)
    owner = scale*policy.share
    shell = scale*(1-policy.share)/policy.shell
    owner_floor = owner*mode.distance_low**2
    shell_floor = shell*mode.shell_distance_low**2
    if owner_floor + shell_floor > loss:
        return None
    owner_hi = min(mode.distance_high, square_root_upper((loss-shell_floor)/owner))
    shell_hi = min(mode.shell_distance_high, square_root_upper((loss-owner_floor)/shell))
    return replace(mode, distance_high=owner_hi, shell_distance_high=shell_hi)


@cache
def check_corner(mode, lo, hi):
    return check_interval(mode, lo, hi)


def certify(mode, lo, hi, depth=0):
    if mode.mixed:
        mode = restrict_mixed_angles(mode, lo, hi)
        if mode is None:
            return 1, depth
    if check_interval(mode, lo, hi):
        return 1, depth
    assert depth<24, (mode.name,mode.mix,float(lo),float(hi),
                      float(mode.distance_low),float(mode.distance_high),
                      float(mode.shell_distance_low),float(mode.shell_distance_high))
    if mode.mixed:
        policy=mode.mix
        loss=policy.loss_upper(hi)
        tau=top_constants(policy.owner_p,policy.shell,policy.share)[3]
        corner=replace(mode,distance_high=mode.distance_low,
                       shell_distance_high=mode.shell_distance_low)
        if (tau*policy.width/2+loss-mixed_incidence_floor(policy,lo)>=-MARGIN
                or not check_corner(corner,lo,hi)):
            mid=(lo+hi)/2
            left,l_depth=certify(mode,lo,mid,depth+1)
            right,r_depth=certify(mode,mid,hi,depth+1)
            return left+right,max(l_depth,r_depth)
        x_span=2*(hi-lo)
        t_span=F(1,5)*(mode.distance_high-mode.distance_low)
        z_span=F(1,8)*(mode.shell_distance_high-mode.shell_distance_low)
        if t_span > max(x_span,z_span):
            mid=(mode.distance_low+mode.distance_high)/2
            parts=(certify(replace(mode,distance_high=mid),lo,hi,depth+1),
                   certify(replace(mode,distance_low=mid),lo,hi,depth+1))
            return sum(x[0] for x in parts),max(x[1] for x in parts)
        if z_span > x_span:
            mid=(mode.shell_distance_low+mode.shell_distance_high)/2
            parts=(certify(replace(mode,shell_distance_high=mid),lo,hi,depth+1),
                   certify(replace(mode,shell_distance_low=mid),lo,hi,depth+1))
            return sum(x[0] for x in parts),max(x[1] for x in parts)
    mid=(lo+hi)/2
    left,l_depth=certify(mode,lo,mid,depth+1)
    right,r_depth=certify(mode,mid,hi,depth+1)
    return left+right,max(l_depth,r_depth)


def structural_checks():
    assert 2*ROUNDING < min(EPS, MARGIN)
    assert TOP_T < TAIL_MAX
    assert LN2_HI < F(52,75)
    h_quarter_lower, h_quarter_upper = entropy(F(1,4))
    assert F(".81") < h_quarter_lower <= h_quarter_upper <= H_HALF < F(13,16)
    assert all(F(1,5) <= m.shell/2 <= F(1,4) for m in MODES if not m.mixed)
    # Endpoint entropy controls the reserve of the unprojected ordinary top.
    delta,mean_h = high_layer_bounds()
    assert HALF < mean_h
    assert delta/HIGH_S < 1-endpoints(HIGH_FLOOR)[1]-MARGIN
    c_low = HIGH_FLOOR*HIGH_S
    assert (1-c_low)**4 < 2**9*c_low**4
    d_actual = deficit_bound(X,OWNER_RHO)/OWNER_RHO
    assert d_actual < 2*OWNER_BAND**2/F(52,75)
    assert F("1.5")*OWNER_RHO+2*X*OWNER_RHO < F("1.5")-EPS
    p = OWNER_QUOTA
    h_lo,h_hi = endpoints(p)
    assert 1-h_lo-p > 0
    assert owner_reserve(OWNER_BAND,p) > 0
    for t in (F(0),OWNER_BAND):
        z = t/(1-2*p)
        assert HALF-owner_reserve(t,p) > (1-p)*OWNER_RHO*(HALF+z)+MARGIN
    distance = OWNER_BAND/(1-2*p)
    assert F(1,20) <= p <= F(3,40)
    assert OWNER_RHO*(HALF+distance) < F(".54")
    assert OWNER_RHO*(h_hi+F(3,4)*(1-entropy(HALF+OWNER_BAND)[0])) < Q-EPS
    assert OWNER_RHO*h_hi < MODULUS
    assert (1+2*h_hi+X)*OWNER_RHO+MODULUS/PRIME_DIVISOR < F("1.5")-EPS

    # Mixed top cores: retained bands, joint geometry, construction.
    assert MIX_POLICIES[0].left==X and MIX_POLICIES[-1].right==MIX_END
    assert all(a.right==b.left for a,b in zip(MIX_POLICIES,MIX_POLICIES[1:]))
    for policy in MIX_POLICIES:
        rho_lo=rho_hi=policy.width
        lam,s,p=policy.share,policy.shell,policy.owner_p
        raw_loss=policy.loss_upper(policy.right)
        assert deficit_bound(policy.right,rho_hi)/rho_lo < F(".02")
        assert (raw_loss+JOINT_PAD)/(rho_lo*lam) < 2*policy.owner_band**2/F(52,75)
        assert (raw_loss+JOINT_PAD)/(rho_lo*(1-lam)*s) < 1-endpoints(policy.shell_floor)[1]
        d0,d1=s*policy.shell_floor,s*(1-policy.shell_floor)
        assert endpoints(d0)[0]+endpoints(d1)[0]>1
        h_lo,h_hi=endpoints(p)
        z=policy.owner_band/(1-2*p)
        assert F(1,20) <= p <= F(3,40)
        ell=(1-lam)*s+lam*h_hi
        alpha=policy.alpha
        assert rho_hi*(endpoints(alpha)[1]+alpha)<F("1.5")-EPS
        assert rho_hi*((1-lam)*endpoints(s)[1]+alpha)+max(0,lam*rho_hi-Q)+2*raw_loss<F("1.5")-EPS
        layer_owner_replay = (rho_hi*(1+(1-lam)*s)+3*raw_loss
                              +max(0,lam*rho_hi-Q))
        assert layer_owner_replay < PREP_BUDGET
        assert rho_hi*(1+ell)+raw_loss+MODULUS/PRIME_DIVISOR<F("1.5")-EPS
        assert rho_hi*ell<MODULUS
        assert rho_hi*alpha/2<Q-EPS
        assert rho_hi*(1-lam)/2 < Q-EPS
        assert rho_hi*lam*(HALF+z)<F(".54")
        assert rho_hi*((1-lam)*s+lam*(h_hi+F(3,4)*(1-endpoints(HALF+policy.owner_band)[0])))<Q-EPS
        top_min=rho_lo*(lam*(HALF-z+(HALF+z)*(h_lo+p))+(1-lam)*endpoints(d0)[0])-raw_loss
        assert top_min+(1-rho_hi)/2>HALF+MARGIN
        assert policy.reserve_bounds(policy.right,0,policy.owner_band,0,policy.shell_band)[0]>0
    for mode in MODES:
        theta = mode.theta
        V, E, R, TAU_LOCAL, CAP, prep_rate = local_constants(theta)
        assert 0 < E < V < HALF and E+R==V
        assert theta*CAP < MODULUS
        d,a,f,tau = top_constants(mode.owner_p,mode.shell,mode.mix.share if mode.mixed else F(0))
        assert d>a>0 and f>0
        p_upper = HALF+mode.shell-endpoints(mode.shell/2)[0]
        kappa = mode.layer_floor
        layer_contrast = entropy((1-kappa)*theta)[1]-entropy(kappa*theta)[0]
        w = 1+mode.max_reserve
        rho = mode.rho(mode.right)
        assert w <= F("1.18")
        assert F(".64") <= mode.rho(mode.left) <= rho <= F(".96")
        assert w/4 < Q-EPS
        assert w*layer_contrast < HALF+mode.movable_bonus-mode.max_reserve-MARGIN
        density = mode.y_max/(1+mode.min_reserve)
        effective_density = mode.y_max/effective_width(1+mode.min_reserve,CAP,extraction_power(mode))
        assert F(75,52)*(1-density/2)-1 >= extraction_power(mode)
        if mode.half_y:
            power = F(".434") if mode.mixed else LOW_Y_POWER
            assert F(75,52)*(1-LOW_Y_CUT/(2*(1+mode.min_reserve)))-1 >= power
        leaf = F(3,8)+f*rho+V*min(w,CAP)/2
        delta = PAGING*max(0,leaf-Q)
        assert delta < DELTA_MAX
        assert leaf+delta/2 < LARGEST_LEAF
        assert LARGEST_LEAF/2 < Q-EPS
        assert F(3,8)+(V/2-theta)*min(w,CAP) > delta/2+MARGIN
        assert (F(3,2)-TAU_LOCAL*w-TAIL_MAX)/2-delta > MODULUS+max(0,LARGEST_LEAF-Q)+EPS
        eta = theta/(2-theta)
        assert (theta-eta*density)/(1-density) < 1-theta
        assert trace_loss(theta, effective_density) < (1-endpoints(kappa)[1])*theta-MARGIN
        assert TAU_LOCAL*w+w*trace_loss(theta,effective_density) < F(".085")
        assert THREE_QUARTERS+(V-theta)*min(w,CAP) > Q+MARGIN
        assert F(3,8)+(V/2-theta)*min(w,CAP) > MARGIN
        assert (F(3,2)-TAU_LOCAL*w-TAIL_MAX)/2 > MODULUS+max(0,LARGEST_LEAF-Q)+EPS
        if mode.owner:
            assert 2*RESERVE_MARGIN > MARGIN
            w_hi = w
            w_lo = 1+mode.reserve
            cap_lo = min(w_lo,CAP)
            extraction_cap = min(CAP, PREP_BUDGET/prep_rate)
            a_theta, _ = trace_constants(theta)
            assert OWNER_RHO**2-1 + a_theta*cap_lo/effective_width(
                w_hi,extraction_cap,extraction_power(mode)) > 0
            Y = X/effective_width(w_lo,CAP,extraction_power(mode))
            assert (1-PAGING/2)*V*OWNER_RHO**2 > E+trace_loss(theta,Y)
            assert OWNER_RHO**2-1 + (
                PREP_BUDGET*(prep_rate-R)*a_theta /
                (prep_rate**2*effective_width(w_hi,extraction_cap,extraction_power(mode)))
            ) > 0
        elif mode.mixed:
            assert mode.min_reserve > 0
            assert tau*rho+mode.mix.loss_upper(mode.right)<F(".06")
        else:
            b = rho/(1-2*mode.reserve)
            if mode.half_y:
                assert mode.reserve > 0 and mode.max_reserve > mode.reserve
                assert 1-2*mode.max_reserve > rho*(1+2*LAYER_DERIVATIVE*mode.distance_low)+MARGIN
            else:
                assert p_upper*b < F(1,5)
                assert 1-b > F(5,4)*p_upper*b*b+MARGIN
            assert mode.shell*rho < MODULUS
            assert tau*rho+mode.top_loss(mode.right) < F(".06")
            assert (1+mode.shell)*rho+F(".06")+MODULUS/PRIME_DIVISOR < F("1.5")-EPS

    assert MODULUS+LARGEST_LEAF+F(".085")+F(".06") < F(3,2)-EPS
    support_cost = max(max(1+m.max_reserve, F(3,2)*(1+m.max_reserve)-Q)
                       for m in MODES)
    assert max(2*MODULUS,support_cost)+F(".085")+F(".06") < F(3,2)-EPS
    assert F(3,2)*PLAIN_RHO+F(".06") < F(3,2)-EPS
    assert F(317,200)*max(OWNER_RHO,PLAIN_RHO,TAIL_RHO) < F(3,2)-EPS
    assert 3**200 < 2**317
    assert TOP_S/4 > F(".1") and TOP_S/2 > F(".2")
    assert entropy(F(".1"))[0]+entropy(F(".2"))[0] > 1
    assert trace_loss(TOP_S,TOP_T) < F(3,16)*TOP_S
    assert HALF+TOP_S-endpoints(TOP_S/2)[1]-trace_loss(TOP_S,TOP_T) > 0
    eta = TOP_S/(2-TOP_S)
    assert (TOP_S-eta*TOP_T)/(1-TOP_T) < 1-TOP_S

    # The half-selected top and the high-deficiency fallback.
    u, a = 1-H_HALF, F(5,4)-3*H_HALF/2
    assert 0 < 1-H_HALF-TAIL_MAX/2
    assert (1-h_quarter_lower)*TAIL_RHO < F(1,5)
    assert 1-TAIL_RHO > F(5,4)*(1-h_quarter_lower)*TAIL_RHO**2
    assert -u*TAIL_RHO+H_HALF-THREE_QUARTERS+TAIL_RHO*TAIL_MAX/2 < -EPS
    assert THREE_QUARTERS-a*TAIL_RHO-u/2-(1-TAIL_RHO/2)*TOP_T < Q-MARGIN
    assert F(3,8)+(H_HALF-HALF)*(TAIL_RHO+1)/4 < Q-EPS
    assert TAIL_RHO/2 < MODULUS and HALF < Q-EPS


MIX_POLICIES = tuple(central_rows())
X, MIX_END = MIX_POLICIES[0].left, MIX_POLICIES[-1].right
MODES = modes()
