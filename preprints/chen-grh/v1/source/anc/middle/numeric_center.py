from numeric_base import D,guard,ROUND_CEILING,np,fu,fd
M=D('.05');P=D('.088889');K0=D('1.00001');EG=D('1.781073');PI=D('3.14159265358979323846')
def ex(x):return x.exp()

def ln(x):return x.ln()

def dec(x):return x if isinstance(x,D) else D(str(x))

def U10(x):return int(((x+guard(x))*D(10)**10).to_integral_value(rounding=ROUND_CEILING))/(10**10)

def dh(t):return 2*ex(-t/2)/t+D('.0000098')/t+ex(-t)

def eps(t):return t*t*ex(-t/2)/(8*PI)

def dir_log1p_ratio(n,s):
    """2 atanh(n/(2s+n)) = log(1+n/s), n≥0,s>0; return upper binary64."""
    n=np.maximum(n,0);tr=fu(n/fd(2*s+n))
    t2=fu(tr*tr)
    assert np.all(t2<.1)
    # Positive series terms through t^11; remainder 2*t^13/[13(1−t²)].
    p=fu(fu(t2/13)/fd(1-t2))
    for k in (11,9,7,5,3,1):p=fu(fu(p*t2)+fu(1./k)) if k!=11 else fu(p+fu(1./11))
    return fu(fu(2*tr)*p)

