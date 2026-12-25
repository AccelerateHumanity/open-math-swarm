# Check: g_p(f, g_eps) ~ C eps^2 with C = -(1/(p-1)) Phi(f)^(-q) * kappa * D > 0, kappa = sum r^2/(n(n-1)) ... (g centred)
import mpmath as mp
from math import factorial as fa
mp.mp.dps=60
def coeffs(r):  # a_k with f = sum (-1)^k a_k x^{n-k}
    c=[mp.mpf(1)]
    for x in r: c=[ (c[k] if k<len(c) else 0) + (x*c[k-1] if k>0 else 0) for k in range(len(c)+1)]
    return c
def conv(r1,r2):
    n=len(r1);a=coeffs(r1);b=coeffs(r2)
    c=[sum(mp.mpf(fa(n-i)*fa(n-k+i))/(fa(n)*fa(n-k))*a[i]*b[k-i] for i in range(k+1)) for k in range(n+1)]
    poly=[(-1)**k*c[k] for k in range(n+1)]
    return sorted(mp.re(z) for z in mp.polyroots(poly,maxsteps=400,extraprec=400))
def score(r): return [sum(1/(r[i]-r[j]) for j in range(len(r)) if j!=i) for i in range(len(r))]
def Phi(r,p): return sum(abs(s)**p for s in score(r))
def F(r,p): return Phi(r,p)**(-1/(p-1))
f=[mp.mpf(x) for x in ('-2.1','-0.3','0.4','1.9','3.0')]; g=[mp.mpf(x) for x in ('-1','-0.2','0.1','0.5','0.6')]
m=sum(g)/len(g); g=[x-m for x in g]; n=len(f)
for p in (1.05,1.3,1.7,1.95):
    p=mp.mpf(p); s=score(f)
    phi=lambda x: abs(x)**(p-2)*x
    D=-(p/2)*sum((phi(s[i])-phi(s[j]))*(s[i]-s[j])/(f[i]-f[j])**2 for i in range(n) for j in range(n) if i!=j)
    kappa=sum(x*x for x in g)/(n*(n-1))   # roots move by eps^2*kappa*s? check
    C=-(1/(p-1))*Phi(f,p)**(-1/(p-1)-1)*kappa*D
    for e in ('1e-2','1e-3','1e-4'):
        e=mp.mpf(e); ge=[e*x for x in g]
        val=F(conv(f,ge),p)-F(f,p)-F(ge,p)
        print(float(p),float(e),mp.nstr(val/e**2,12),mp.nstr(C,12))
