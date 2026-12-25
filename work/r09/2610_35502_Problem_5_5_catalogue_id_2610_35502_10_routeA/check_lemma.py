"""Fluctuation lemma: quantiles over slopes t of min over configurations of max_{1<=m<=ck}|A_m|.
The lemma predicts quantiles bounded below independently of k (h >= k/10)."""
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(5)
def D(m,t,h): return (1-np.exp(-2j*np.pi*((m*t*h)%1)))/(1-np.exp(-2j*np.pi*((m*t)%1)))
for c in (1/26,1/4):
  for k in (400,1600,6400,25600):
    one=[];two=[]
    for t in rng.random(60):
        m=np.arange(1,int(c*k)+1)
        # the frequencies with ||mt|| small carry the maximum; keep the 40 best
        d=np.abs(m*t-np.round(m*t)); m=m[np.argsort(d)[:40]]
        h=np.arange(k//10,k+1); a=np.abs(D(m[:,None],t,h[None,:])).max(0)/k
        one.append(a.min())
        b=9.
        F=lambda z: np.abs(np.exp(-2j*np.pi*m*z[0])*D(m,t,h1)+D(m,t,h2)).max()/k
        for _ in range(150):
            h1,h2=rng.integers(k//10,k+1,2)
            z=rng.random(2000); v=np.abs(np.exp(-2j*np.pi*m[:,None]*z)*D(m,t,h1)[:,None]+D(m,t,h2)[:,None]).max(0)/k
            b=min(b,v.min())
        # touching intervals (total length h) are the N=1 case and are the natural enemy
        two.append(min(b,1))
    q=[.05,.1,.25,.5]
    print(f"c={c:.3f} k={k} N=1 exact min over h, t-quantiles 5,10,25,50%:",np.quantile(one,q).round(5),"N=2 random:",np.quantile(two,q).round(5),flush=True)
