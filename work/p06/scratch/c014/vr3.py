# min-volume circumscribed parallelepiped ratio in R^3, exhaustive over vertices of polar difference body (Problem 35)
import numpy as np, sys
from scipy.spatial import ConvexHull
def f(p):
    try:
        C=ConvexHull(p); D=(p[:,None]-p[None]).reshape(-1,3); Q=ConvexHull(D)
    except Exception: return 0,0
    U=Q.equations[:,:3]/-Q.equations[:,3:]
    U=np.unique(np.round(U,10),axis=0); U=U[(U@np.array([1,.3141,.02718]))>0]
    X=np.cross(U[:,None],U[None]).reshape(-1,3)
    return 1/(C.volume*abs(X@U.T).max()), len(C.vertices)
if __name__=="__main__":
    rng=np.random.default_rng(int(sys.argv[1])); import time; t=time.time(); top=0
    print('simplex',f(np.vstack([np.zeros(3),np.eye(3)])))
    while time.time()-t<float(sys.argv[2]):
        m=int(rng.integers(5,10)); p=rng.normal(size=(m,3)); v=f(p)[0]; sig=.4
        for it in range(1200):
            q=p+sig*rng.normal(size=p.shape)*(rng.random((m,1))<.4); w=f(q)[0]
            if w>v: p,v=q,w
            else: sig=max(sig*.99,.002)
        r=f(p); 
        if v>top or v>3: top=max(v,top); print(m,round(v,5),r[1],flush=True); 
        if v>3.001: print(repr(p-p[0]))
