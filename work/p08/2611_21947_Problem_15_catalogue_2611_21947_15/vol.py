# D0(K)=max det(w1,w2,w3), w1,w2,w3,-(w1+w2+w3) in K. If D0(M)D0(M°)<16/27 then d_ctr(T,M)>3.
import numpy as np
from scipy.optimize import minimize
from scipy.spatial import ConvexHull
rng=np.random.default_rng(1)
S=np.array([[1,0,0],[0,1,0],[0,0,1],[-1,-1,-1]],float)
def D0(H,starts=60): # K={|h.x|<=1}
    def f(x): return -np.linalg.det(x.reshape(3,3))
    def g(x):
        w=x.reshape(3,3); return -np.array([np.cross(w[1],w[2]),np.cross(w[2],w[0]),np.cross(w[0],w[1])]).ravel()
    A=np.array([np.kron(s,h) for s in S for h in H]); A=np.vstack([A,-A])
    best=0;xb=None
    for _ in range(starts):
        x=rng.normal(size=9); x/=np.abs(A@x).max()
        if f(x)>0: x=-x
        o=minimize(f,x,jac=g,constraints=[dict(type='ineq',fun=lambda x:1-A@x,jac=lambda x:-A)],method='SLSQP',options=dict(maxiter=200,ftol=1e-12))
        if (1-A@o.x).min()>-1e-7 and -o.fun>best: best=-o.fun;xb=o.x.reshape(3,3)
    return best,xb
def pol(p):
    Q=np.vstack([p,-p]); E=ConvexHull(Q).equations; H=-E[:,:3]/E[:,3:]
    H=np.unique(np.round(H,9),axis=0); return np.array([h for h in H if tuple(h)>tuple(-h)])
def prod(p,st=40):
    a=D0(p,st); b=D0(pol(p),st); return a[0]*b[0]*27/16,a,b
if __name__=="__main__":
    I=np.eye(3)
    print('octa',prod(I)[0]); print('cube',prod(pol(I))[0])
    for t in (.6,.75,1,1.5,2,2.5,3,5): 
        r=prod(np.vstack([I,[t]*3])); print('t',t,r[0],r[1][0],r[2][0],flush=True)
    a=(1+5**.5)/2; print('icosa',prod(np.array([[0,1,a],[0,1,-a],[1,a,0],[1,-a,0],[a,0,1],[a,0,-1]]))[0])
    print('hex',prod(np.array([[1,0,0],[0,1,0],[1,1,0],[0,0,1]],float))[0])
    for k in (4,4,4,4,5,5,6,6,7,8,8,12): print(k,prod(rng.normal(size=(k,3)),25)[0],flush=True)
