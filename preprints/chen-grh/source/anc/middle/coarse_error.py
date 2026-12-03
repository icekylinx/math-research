from all_moduli import D,num,HALF,ONE,HARD,RHO,BETA,SIG,LOG2,LOG4,PI,dh,moments,up,U,highint,LT,LOGP,eps
from ramp_moduli import AH,WIDTH
def bound(lo,hi,eta):
    lo,hi,e=map(num,(lo,hi,eta));d=SIG-HALF;s0=HALF+(d*(d+AH)).sqrt();c=AH/(2*(s0-HALF))
    v=HALF-d*(1-BETA-2*e);q=1-2*e;b=D('.44');delta=D(8)/33;l=e*lo
    assert min(v-b,v-(b+q)/2,v-q/2,v)>2/lo and hi>=lo and l>=20
    # Fixed Euler tail (independent of target logarithm).
    U0=sum((x/((s0*x).exp()-1) for x in LOGP),D(0))
    U0+=((1-s0)*LT).exp()*((1+eps(LT))*s0/(s0-1)-sum(LOGP)/1000)/(1-(-s0*LT).exp())
    c0=c*(-PI.ln()+((s0+1)/2).ln()+1/(3*s0*s0)+2*U0)
    K=highint((e*hi+WIDTH)/LOG2);kl=highint(l/LOG2)
    E=4*LOG4+2*LOG4*K*(-l/6).exp()
    E+=(LOG2*(1+2/(kl*SIG-1))/(1-(-SIG*LOG2).exp())+AH/(SIG*(SIG+AH))+(1+AH/SIG).ln()/2)*(-l/2).exp()
    mult=(1+(-(AH+d)*WIDTH).exp())/(1-(-AH*WIDTH).exp())
    g=mult*(c*b/e+(c*D(165).ln()+c0+E)/l);s=mult*c/l
    j0,j1,j2,_=moments(SIG);J=g*g*j0+2*g*s*j1+s*s*j2
    H=(1/(2*d*BETA*lo)+dh(BETA*lo)).sqrt()
    Z=delta*RHO*((b-v)*lo-4).exp()+2*(-v*lo).exp()
    Z+=(D(2)).sqrt()*delta*RHO.sqrt()*(((b+q)/2-v)*lo-2).exp()+D(2).sqrt()*((q/2-v)*lo).exp()
    return U(D('1.35')*H*J*lo*lo*Z)
if __name__=='__main__':
 import sys
 for l in map(D,sys.argv[1:]):print(l,bound(l,D(1500),D('.334')))
