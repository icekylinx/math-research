"""Enumerate all squarefree lists independently and check the rounded support in each shell."""
from all_moduli import D,primes,LOG2,lowint,highint
from log_count import buckets
def test(logD,delta):
    mmax=highint(logD.exp());ps=[p for p in primes(highint((logD/3).exp())) if p not in (2,3,5,11)]
    hist={}
    def visit(i,m,k,j):
        key=0 if k==0 else 2**lowint(j*delta/LOG2)
        hist[key]=hist.get(key,0)+1
        for t in range(i-1,-1,-1):
            p=ps[t];n=m*p
            if n>mmax or (not k%2 and n*p*p>logD.exp()):continue
            visit(t,n,k+1,j+int(D(p).ln()/delta))
    visit(len(ps),1,0,0)
    ans={x:c for x,y,c in buckets(logD,delta)}
    assert all(n<=ans.get(x,0) for x,n in hist.items())
    print(logD,delta,sum(hist.values()),sum(ans.values()))
if __name__=='__main__':
    for d in map(D,('8','10','12','13','15','16','18')):
        test(d,D('.02'))
