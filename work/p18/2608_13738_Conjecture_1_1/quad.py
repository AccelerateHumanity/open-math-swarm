# feasibility: k, red a,c and blue -b,-d alternating in unit disk about k, all sums |s+t|>1, and -a.. outside conv(a,b,c,d)
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(1)
def seg(p,s,t):
    u=t-s;l=max(0,min(1,np.dot(p-s,u)/(u@u+1e-15)));return np.linalg.norm(p-s-l*u)
from itertools import combinations
def outs(p,P):
    # signed dist outside conv P (positive outside): max over directions of min
    c=[]
    best=-9
    for i,j in combinations(range(len(P)),2):
        n=P[j]-P[i];n=np.array([-n[1],n[0]]);L=np.linalg.norm(n)
        if L<1e-9: continue
        n/=L
        v=(P-P[i])@n
        w=(p-P[i])@n
        if v.max()<=1e-12: best=max(best,w)
        if v.min()>=-1e-12: best=max(best,-w)
    return best
def f(z,full=False):
    k=z[:2]; ang=z[2:6]; rad=1/(1+z[6:10]**2)
    th=ang
    pts=[k+rad[i]*np.array([np.cos(th[i]),np.sin(th[i])]) for i in range(4)]
    a,mb,c,md=pts; P=np.array([a,-mb,c,-md])
    m=9
    for i in range(4):
        for j in range(i,4): m=min(m,np.linalg.norm(P[i]+P[j])-1)
    o=min(outs(-p,P) for p in P)
    # alternation: sorted
    g=np.diff(np.append(th,th[0]+2*np.pi)); alt=min(g)
    if full: return m,o,P,k
    return -min(m,o,alt)
best=9;R=[]
for t in range(400):
    z=np.concatenate([rng.normal(size=2)*rng.choice([.3,1,3]),np.sort(rng.uniform(0,2*np.pi,4)),rng.normal(size=4)*.3])
    for _ in range(4):
        r=minimize(f,z,method='Nelder-Mead',options=dict(maxiter=6000,maxfev=6000,xatol=1e-10,fatol=1e-12,adaptive=True));z=r.x
    R.append(r.fun)
    if r.fun<best: best=r.fun; print(t,-best,f(z,True),flush=True)
print(sorted(R)[:10])
