"""Numerical minimum over SO(3) of sum w(e_i)/d(e_i) for tetrahedra (evidence only)."""
import numpy as np
from scipy.optimize import minimize
from scipy.spatial.transform import Rotation as R
rng=np.random.default_rng(1)
def P29(V,starts=60):
    B=np.linalg.inv(np.hstack([np.ones((4,1)),V])); u=B[1:].T
    def f(r):
        U=R.from_rotvec(r).as_matrix(); p=V@U.T
        return ((p.max(0)-p.min(0))*0.5*np.abs(u@U.T).sum(0)).sum()
    X=[rng.normal(size=3)*1.5 for _ in range(starts*4)]; X.sort(key=f)
    o=min((minimize(f,x,method='Nelder-Mead',options=dict(xatol=1e-9,fatol=1e-12,maxiter=2000)) for x in X[:starts]),key=lambda o:o.fun)
    return o.fun,R.from_rotvec(o.x).as_matrix()
if __name__=="__main__":
    V=np.array([[0,0,0],[2,2,1],[0,-1,-1],[1,0,0]],float); print("counterexample",P29(V,100))
    best=0;bv=None
    for _ in range(400):
        V=rng.normal(size=(4,3)); f=P29(V,8)[0]
        if f>best: best,bv=f,V
    print("random best",best)
    s=.3
    for k in range(1500):
        W=bv+s*rng.normal(size=(4,3)); f=P29(W,8)[0]
        if f>best: best,bv=f,W
        else: s=max(s*.997,.003)
    print("climbed",P29(bv,200)[0],bv.tolist())
