"""Enclose all-active virtual coordinate costs and the averaged signed principal."""
from pathlib import Path
from all_moduli import D, ONE, num, primes, guard, highint,lowint,dh
from functools import lru_cache
from principal_mean import evaluate
from tempfile import TemporaryDirectory
G=10**6;K0=D('1.0002');BASE=Path(__file__).resolve().parent
@lru_cache(maxsize=1)
def bounds():
    c=10**6;v=D(1);lc=D(c).ln()
    for p in primes(c):
        if p>2:v*=D(p-2)/(p-1)
    z=v*lc/D('.3375');t=dh(lc)+D(2)/(c-3)
    return z*(-t).exp()-D('1e-38'),z*t.exp()+D('1e-38')
@lru_cache(maxsize=400)
def principal(logD,bins=2,upper_level=None):
    logD=num(logD);upper_level=logD if upper_level is None else num(upper_level)
    assert upper_level>=logD
    Tlo,Thi=bounds();ll=upper_level/K0;ll0=logD/K0
    # X_p >=log p/K0 for y>=1090697. The deterministic first-prefix support is therefore p³<=D.
    n=highint((upper_level/3).exp());ps=primes(n);v=D(1)
    with TemporaryDirectory() as td:
        file=Path(td)/'costs'
        with file.open('w') as f:
            for p in ps:
                if p in (2,3,5,11):continue
                xlo=Tlo/v;xhi=Thi/v;vp=D(p-2)/(p-1)
                if 3*xlo>ll+D('1e-34'):break
                row=[p,lowint(G*xlo),highint(G*xhi/vp)]
                for i in range(bins):
                    row.extend((lowint(G*xlo*(bins*(p-1))/(bins*(p-1)-i)),highint(G*xhi*(bins*(p-1))/(bins*(p-1)-i-1))))
                print(*row,file=f);v*=vp
        ev,od,p,S=evaluate(highint(G*ll),lowint(G*ll0),bins,file)
    assert 0<p<S
    return D(p)/S,D(ev)/S,D(od)/S
if __name__=='__main__':
 import sys;print(principal(*sys.argv[1:]))
