import numpy as np
from scipy.optimize import minimize
from numpy.polynomial.legendre import leggauss, Legendre
rng=np.random.default_rng(1)
def F(x,g,w):
    n=len(x);d=x[:,None]-x[None,:]+np.eye(n)
    L=np.array([np.prod([(g-x[i])/d[k,i] for i in range(n) if i!=k],axis=0) for k in range(n)])
    return float((L**2).sum(0)@w)
for n in range(2,11):
    g,w=leggauss(n+1); res=[]
    f=lambda y:F(np.sin(y),g,w)
    for r in range(15):
        y=np.arcsin(np.cos((2*np.arange(n)+1)*np.pi/2/n))+ (0.02+0.3*(r%3))/n*rng.normal(size=n)
        o=minimize(f,y,method='BFGS',options=dict(gtol=1e-9,maxiter=500))
        res.append((o.fun,tuple(np.round(np.sort(np.sin(o.x)),7))))
    res.sort(); vals=sorted({round(r[0],8) for r in res})
    print(n,'%.12f'%res[0][0],'n(2-M)=%.6f'%(n*(2-res[0][0])),'fejer=%.12f'%(2-2/(2*n-1)),vals[:3],res[0][1],flush=True)
