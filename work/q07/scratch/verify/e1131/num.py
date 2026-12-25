import numpy as np, subprocess
from scipy.optimize import minimize
from numpy.polynomial import legendre as L
g,wg=L.leggauss(24)
def I(th):
    x=np.concatenate([[1],np.cos(th),[-1]]);r=0
    for k in range(len(x)):
        o=np.delete(x,k); r+=wg@np.prod((g[:,None]-o)/(x[k]-o),1)**2
    return r
rng=np.random.default_rng(1)
for n in range(4,8):
    best=None
    for _ in range(40):
        f=lambda t:min(I(t),1e6) if len(set(t))==len(t) else 1e6
        r=minimize(f,np.sort(rng.uniform(0,np.pi,n-2)),method='BFGS',options=dict(gtol=1e-9))
        if best is None or r.fun<best.fun: best=r
    t=np.sort(best.x%(2*np.pi)); t=np.sort(np.where(t>np.pi,2*np.pi-t,t)); print(n,repr(best.fun),t,flush=True)
    if n<8:
        t=(t+np.pi-t[::-1])/2
        print(subprocess.run(['./bb',str(n),'0.003' if n==7 else '0.004',repr(float(I(t))+1e-9)]+[repr(float(z)) for z in t],capture_output=True,text=True).stdout,flush=True)
