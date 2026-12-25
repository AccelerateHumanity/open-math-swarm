import numpy as np, math, sys
from scipy.optimize import least_squares
def gbin(a,k):
    r=1.0
    for i in range(k): r*= (a-i)/(i+1)
    return r
def resid(x,d,k):
    A=np.exp(x[:k]); A/=A.sum(); u=x[k:2*k]; v=x[2*k:]
    res=[]
    for n in range(d-1,d*k-1):
        s=0.0
        for m in range(1,n+2):
            r=n+1-d*m
            if r<0: break
            s+=gbin(1/d,m)*gbin(1-d*m,r)*np.sum(A*v**m*u**r)
        res.append(s)
    res.append(np.sum(A*v*v)-1.0)  # normalization excludes v=0
    return np.array(res)
d,k=int(sys.argv[1]),int(sys.argv[2])
rng=np.random.default_rng(1); best=1e9
for trial in range(300):
    x0=np.concatenate([rng.normal(size=k),rng.normal(scale=2,size=k),rng.normal(scale=2,size=k)])
    try: sol=least_squares(resid,x0,args=(d,k),xtol=1e-14,ftol=1e-14,max_nfev=4000)
    except Exception: continue
    c=np.linalg.norm(sol.fun)
    if c<best: best=c; bx=sol.x
print(d,k,"best residual",best)
A=np.exp(bx[:k]);A/=A.sum();print("A",A,"u",bx[k:2*k],"v",bx[2*k:])
