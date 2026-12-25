import numpy as np
from scipy.optimize import minimize
from scipy.spatial.transform import Rotation as R
V=np.array([[0,0,0],[2,2,1],[0,-1,-1],[1,0,0]],float)
B=np.linalg.inv(np.c_[V,np.ones(4)].T)      # barycentric coords: lam = B @ (x,1)
g=B[:,:3]                                   # gradients
def ratio(V,g,q):
    F=R.from_rotvec(q).as_matrix(); w=np.ptp(V@F,axis=0); inv=np.abs(g@F).sum(0)/2   # 1/longest chord
    return (w*inv).sum()
def best(V,g,k,s):
    rng=np.random.default_rng(s); b=9
    for _ in range(k):
        r=minimize(lambda q:ratio(V,g,q),rng.normal(size=3)*1.5,method='Nelder-Mead',options=dict(xatol=1e-10,fatol=1e-12,maxiter=1500)); b=min(b,r.fun)
    return b
print('counterexample min ratio',best(V,g,150,1))
W=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float); h=np.linalg.inv(np.c_[W,np.ones(4)].T)[:,:3]
print('regular tetrahedron (control)',best(W,h,60,2))
