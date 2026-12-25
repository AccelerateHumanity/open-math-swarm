import numpy as np
from scipy.optimize import minimize, linprog
from scipy.spatial.transform import Rotation as R
rng=np.random.default_rng(1)
def bary(V): # V (n+1)xn -> gradients u_j rows
    n=V.shape[1]; B=np.linalg.inv(np.hstack([np.ones((n+1,1)),V])); return B[1:].T
# Problem 29: simplex, sum w_i/d_i over frames
def P29(V,starts=60):
    u=bary(V)
    def f(r):
        U=R.from_rotvec(r).as_matrix()
        p=V@U.T; w=p.max(0)-p.min(0); di=0.5*np.abs(u@U.T).sum(0)
        return (w*di).sum()
    return min(minimize(f,rng.normal(size=3)*1.5,method='Nelder-Mead',options=dict(xatol=1e-9,fatol=1e-12,maxiter=2000)).fun for _ in range(starts))
def P30(V,starts=40):
    u=bary(V)
    def lam(U,r):
        m=(np.abs(u@U.T)*r).max(1).sum()
        p=(V@U.T)/r
        s=np.array([[a,b,c] for a in(1,-1) for b in (1,-1) for c in (1,-1)])
        q=p@s.T  # s.(p-t)<=L
        h=q.max(0)
        # min L: h_s - s.t<=L
        res=linprog([0,0,0,1],A_ub=np.hstack([-s,-np.ones((8,1))]),b_ub=-h,bounds=[(None,None)]*4,method='highs')
        return m*res.fun
    def f(x): return lam(R.from_rotvec(x[:3]).as_matrix(),np.exp(np.array([x[3],x[4],0])))
    best=9
    c=[]
    for _ in range(starts*3):
        x=np.r_[rng.normal(size=3)*1.5,rng.normal(size=2)]; c.append((f(x),tuple(x)))
    c.sort()
    for _,x in c[:8]:
        o=minimize(f,x,method='Nelder-Mead',options=dict(xatol=1e-6,fatol=1e-8,maxiter=700)); best=min(best,o.fun)
    return best
def main():
    T=[np.array([[-4,0,0],[4,0,0],[2,1,0],[-2,-1,1]],float),
       np.array([[-4,0,0],[4,0,0],[2,1,.5],[-2,-1,.5]],float),
       np.array([[-4,0,0],[4,0,0],[1,2,1],[-1,-2,1]],float),
       np.array([[-4,0,0],[4,0,0],[2,2,1],[-2,-2,1]],float),
       np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float)]
    for V in T: print('P29',V.tolist(),P29(V),'P30',P30(V),flush=True)
    for _ in range(12):
        V=rng.normal(size=(4,3)); print('rand',P29(V,30),P30(V),flush=True)
main()
