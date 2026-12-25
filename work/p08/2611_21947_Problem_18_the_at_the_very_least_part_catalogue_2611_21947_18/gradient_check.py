import numpy as np
from scipy.optimize import least_squares
S=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1.]])
L=np.array([[1,0,0],[0,1,0],[0,0,1],[1,1,1.]])
rng=np.random.default_rng(0)
for c in ([1,1,1,1],[1,1,2,2],[1,1,2,3],[1,2,3,4],[1,1,1,2]):
    c=np.array(c,float)
    def f(a):
        X=L@a.reshape(3,3); return np.concatenate([X.T@(c*(X@s)**3)-27*s for s in S])
    b=min((least_squares(f,3*rng.normal(size=9),xtol=1e-15,ftol=1e-15,gtol=1e-15).cost for _ in range(150)))
    print(c,b)
