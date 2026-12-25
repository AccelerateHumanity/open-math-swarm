import mpmath as mp
from math import factorial as fa
mp.mp.dps=80
def coeffs(r):
    c=[mp.mpf(1)]
    for x in r: c=[(c[k] if k<len(c) else 0)+(x*c[k-1] if k>0 else 0) for k in range(len(c)+1)]
    return c
def conv(r1,r2):
    n=len(r1);a=coeffs(r1);b=coeffs(r2)
    c=[sum(mp.mpf(fa(n-i)*fa(n-k+i))/(fa(n)*fa(n-k))*a[i]*b[k-i] for i in range(k+1)) for k in range(n+1)]
    z=mp.polyroots([(-1)**k*c[k] for k in range(n+1)],maxsteps=2000,extraprec=2000)
    assert max(abs(mp.im(w)) for w in z)<mp.mpf(10)**-40, z
    return sorted(mp.re(w) for w in z)
def score(r): return [sum(1/(r[i]-r[j]) for j in range(len(r)) if j!=i) for i in range(len(r))]
def Phi(r,p): return sum(abs(s)**p for s in score(r))
def F(r,p): return Phi(r,p)**(-1/(p-1))
if __name__=='__main__':
    f=[mp.mpf(x) for x in '-1.672 0.316 0.336 0.338 0.34 0.343'.split()]
    g=[mp.mpf(x) for x in '-82.066 16.405 16.408 16.41 16.413 16.43'.split()]
    h=conv(f,g)
    for p in (1,):
        print([mp.nstr(mp.log(Phi(x,p)),10) for x in (f,g,h)])
