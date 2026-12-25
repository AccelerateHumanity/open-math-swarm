"""Independent numerical sanity check (not a proof): d^cen(M,T) by SLSQP.
S has vertices l*w_i, w_i on/in M (F(w_i)<=1), sum w_i=0.  M in S iff support function of M
satisfies h_M(g_i)<=1 where barycentric b_i=(1+g_i.x)/4, i.e. min over x in M of g_i.x >= -1.
Ratio = max_i h_M(g_i) * max_i F(v_i)^(1/4), scale invariant. h_M computed by a dense sampling + polish.
Also Monte-Carlo-free sanity of the definition: the ratio for T against T is 1 is not tested here."""
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(7)
L=np.array([[1,0,0],[0,1,0],[0,0,1],[1,1,1.]]);c=np.array([1,2,3,4.])
F=lambda x:((x@L.T)**4)@c
k=np.arange(20000)+.5
ph=np.arccos(1-k/20000);th=np.pi*(1+5**.5)*k
U=np.c_[np.cos(th)*np.sin(ph),np.sin(th)*np.sin(ph),np.cos(ph)]
U=U/F(U)[:,None]**.25       # half of boundary of M (symmetric)
def ratio(a):
    V=np.vstack([a.reshape(3,3),-a.reshape(3,3).sum(0)])
    if abs(np.linalg.det(V[:3]))<1e-7: return 1e3
    W=np.linalg.inv(np.c_[V,np.ones(4)])   # columns: barycentric functionals (g,const)
    G=4*W[:3]
    return np.abs(U@G).max()*F(V).max()**.25
best=9
for t in range(25):
    x=rng.normal(size=9)
    for _ in range(3):
        r=minimize(ratio,x,method='Nelder-Mead',options=dict(maxiter=2500,adaptive=True,xatol=1e-9,fatol=1e-10));x=r.x
    best=min(best,r.fun)
    print(t,round(r.fun,5),round(best,5),flush=True)
