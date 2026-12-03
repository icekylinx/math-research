"""Independent finite rational enumeration against the signed, grouped integer bounds."""
from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
from tempfile import TemporaryDirectory
from principal_mean import evaluate
ROOT=Path(__file__).resolve().parent
P=(7,13,17,19,23,29,31,37)
def brute(threshold,P,points):
    E=F(1);O=F(0)
    for n in range(1,len(P)+1):
        for sub in combinations(range(len(P)),n):
            choices=1;den=1
            for k in sub:choices*=len(points[k]);den*=P[k]-1
            passed=0
            # Enumerate all joint actual coordinate outcomes, without replacing earlier coordinates.
            for values in product(*(points[k] for k in reversed(sub))):
                prefix=0
                for i,x in enumerate(values,1):
                    prefix+=x
                    if i%2 and prefix+2*x>threshold:break
                else:passed+=1
            weight=F(passed,den*choices)
            if n%2:O+=weight
            else:E+=weight
    return E,O
def test(pcount,bins,levels):
    p=P[:pcount];points=[[70+10*i+2*k for k in range(2*bins)] for i in range(pcount)]
    with TemporaryDirectory() as d:
        fn=Path(d)/'in'
        with fn.open('w') as f:
            for prime,x in zip(p,points):
                rows=[prime,min(x),max(x)]
                for j in range(bins):rows.extend((x[2*j],x[2*j+1]))
                print(*rows,file=f)
        for n in levels:
            e,o=brute(n,p,points)
            a,b,out,S=evaluate(n,n,bins,fn)
            assert F(a,S)>=e and F(b,S)<=o and F(out,S)>=F(27,80)*(e-o)
            print(pcount,bins,n,float(F(a,S)-e),float(o-F(b,S)))
if __name__=='__main__':
    test(6,1,(280,355,391,461,555))
    test(6,2,(282,357,397,467,556))
    test(8,1,(485,556,621))
