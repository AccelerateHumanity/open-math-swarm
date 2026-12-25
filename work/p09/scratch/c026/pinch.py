# 2605.17782 Conj 5.1: minimise (avg - pinched)/pinched over random PSD pairs
import numpy as np
from scipy.optimize import minimize
from math import comb
rng=np.random.default_rng(1)
def f(d,n,m,p):
    a=np.sort(p[:d]**2);M=p[d:].reshape(d,-1);B=M@M.T
    A=np.diag(a);S={}
    for i in range(n+1):
        for j in range(m+1):
            if i==j==0:S[0,0]=np.eye(d);continue
            S[i,j]=(A@S[i-1,j] if i else 0)+(B@S[i,j-1] if j else 0)
    x=np.trace(S[n,m])/comb(n+m,n);y=np.sum(a**n*np.diag(B)**m)
    return (x-y)/(np.trace(A)**n*np.trace(B)**m+1e-300)
for d in (2,3,4):
  for n in range(1,8):
    for m in range(3,7):
      best=9
      for t in range(6):
        k=rng.integers(1,d+1);p=rng.normal(size=d+d*k)*np.exp(rng.normal(size=d+d*k)*1.0)
        r=minimize(lambda p:f(d,n,m,p)*1e3,p,method='Nelder-Mead' if d==2 else 'BFGS',options={'maxiter':300})
        best=min(best,r.fun/1e3)
      if best<-1e-9:print(d,n,m,best,flush=True)
print('done')
