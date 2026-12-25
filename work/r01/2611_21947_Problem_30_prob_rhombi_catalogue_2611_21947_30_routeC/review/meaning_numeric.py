# Independent sanity check (floating point, search only => upper estimates of d(T)).
# For a simplex T with vertices v_j and barycentric gradients g_j, frame e_i, half-axes r_i, outer centre c:
#   ratio = [max_j sum_i |<v_j-c,e_i>|/r_i] * [sum_j max_i r_i |<g_j,e_i>|]
import numpy as np
from scipy.optimize import differential_evolution, minimize
def setup(V):
    M=np.c_[V,np.ones(4)]; G=np.linalg.inv(M)[:3].T
    def f(q):
        q=np.atleast_2d(q.T)               # (S,9): quaternion 4, log r 2, centre as affine weights 3
        w,x,y,z=(q[:,:4]/np.linalg.norm(q[:,:4],axis=1)[:,None]).T
        R=np.array([[1-2*(y*y+z*z),2*(x*y-z*w),2*(x*z+y*w)],[2*(x*y+z*w),1-2*(x*x+z*z),2*(y*z-x*w)],
                    [2*(x*z-y*w),2*(y*z+x*w),1-2*(x*x+y*y)]]).transpose(2,0,1)
        r=np.exp(np.c_[np.zeros(len(q)),q[:,4:6]])
        b=np.c_[q[:,6:9],1-q[:,6:9].sum(1)]; c=b@V
        D=V[None]-c[:,None]
        out=(abs(np.einsum('sji,sik->sjk',D,R.transpose(0,2,1).transpose(0,2,1)))/r[:,None]).sum(2).max(1)
        inn=(abs(np.einsum('ji,sik->sjk',G,R))*r[:,None]).max(2).sum(1)
        return out*inn
    return f
def d(V,seeds=6,L=6):
    f=setup(np.array(V,float)); best=9e9
    for s in range(seeds):
        o=differential_evolution(f,[(-1,1)]*4+[(-L,L)]*2+[(-1,1.5)]*3,vectorized=True,updating='deferred',popsize=60,maxiter=4000,tol=1e-10,seed=s,polish=False)
        x=o.x
        for _ in range(4):
            x=minimize(lambda q:float(f(q[:,None])[0]) if q.ndim==1 else f(q),x,method='Nelder-Mead',options=dict(maxiter=20000,maxfev=20000,xatol=1e-10,fatol=1e-12)).x
        best=min(best,float(f(x[:,None])[0]))
    return best
print('regular',d([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]]),flush=True)
print('corner',d([[0,0,0],[1,0,0],[0,1,0],[0,0,1]]),flush=True)
for e in (1,.5,.3,.2,.1,.05,.02): print(e,d([[0,0,0],[0,e,0],[1,0,e],[2,0,0]]),flush=True)
