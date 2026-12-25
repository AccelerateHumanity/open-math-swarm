# Independent sanity check of the definition: d_ctr(T,M) for M=conv(+-p_i), T a fixed tetrahedron.
# Parametrise the affine image of M inside T by centre z and matrix A (scaled as large as fits in T);
# lam = max_j ||A^-1(v_j - z)||_M. Local search only, so it gives upper values of the infimum.
import numpy as np
from scipy.optimize import minimize
from scipy.spatial import ConvexHull
V=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float)   # T={-V_j.x<=1}
def run(p,starts=60,seed=1):
    rng=np.random.default_rng(seed); Q=np.vstack([p,-p]); E=ConvexHull(Q).equations; H=-E[:,:3]/E[:,3:]
    def f(x):
        z=x[:3]; A=x[3:].reshape(3,3); s=1+V@z
        if s.min()<=1e-9 or abs(np.linalg.det(A))<1e-12: return 1e3
        t=(np.abs(V@A@p.T).max(1)/s).max()     # A/t fits in T
        return t*(H@np.linalg.solve(A,(V-z).T)).max()
    best=9e9
    for _ in range(starts):
        x=np.r_[rng.normal(size=3)*.1,rng.normal(size=9)]
        for _ in range(6): x=minimize(f,x,method='Nelder-Mead',options=dict(maxiter=6000,maxfev=6000,adaptive=True,xatol=1e-10,fatol=1e-11)).x
        best=min(best,f(x))
    return best
I=np.eye(3)
print('octahedron (paper Thm 28: 3)',run(I,15),flush=True)
print('cube (paper Thm 28: 3)',run(V,15),flush=True)
print('conv(+-e_i,+-(2,2,2))',run(np.vstack([I,[2,2,2]])),flush=True)
