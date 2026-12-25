"""Own estimate (not a proof) of min l over S with M in S in lM, all centroids 0, by SLSQP."""
import numpy as np, sys
from scipy.optimize import minimize
S=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1.]]); L=np.array([[1,0,0],[0,1,0],[0,0,1],[1,1,1.]])
def supp(g,c):
    """max g.x on M and the maximiser; Newton for L^T c (Lx)^3 = g"""
    x=np.linalg.solve(L.T@(c[:,None]*L),g)
    f=lambda x:c@(L@x)**4/4-g@x
    for _ in range(200):
        y=L@x; r=L.T@(c*y**3)-g
        if abs(r).max()<1e-13: break
        d=np.linalg.solve(L.T@((3*c*y*y)[:,None]*L)+1e-14*np.eye(3),r); t=1.
        while f(x-t*d)>f(x)+1e-16 and t>1e-12: t/=2
        x=x-t*d
    x=x/(c@(L@x)**4)**.25
    return g@x,x
def run(c,k,rng):
    c=np.array(c,float); best=(9,)
    # variables: W = matrix with x = W^T u, l^4; the rows of N=W^-1 satisfy u = N^T x
    def cons(p):
        W=p[:9].reshape(3,3); V=S@W; N=np.linalg.inv(W)   # u = x N ; s.u = x.(N s)
        return np.concatenate([p[9]-c@(L@V.T)**4, [1-supp(N@s,c)[0] for s in S]])
    for _ in range(k):
        W=rng.normal(size=(3,3)); 
        if abs(np.linalg.det(W))<.1: continue
        m=max(supp(np.linalg.inv(W)@s,c)[0] for s in S); W*=m
        p=np.append(W.ravel(),max(c@(L@(S@W).T)**4))
        try: r=minimize(lambda p:p[9]/100,p,jac=lambda p:np.eye(10)[9]/100,constraints=dict(type='ineq',fun=cons),method='SLSQP',options=dict(maxiter=500,ftol=1e-13))
        except Exception: continue
        if cons(r.x).min()>-1e-7 and r.x[9]**.25<best[0]: best=(r.x[9]**.25,r.x[:9].reshape(3,3))
    return best
rng=np.random.default_rng(7)
for c in ((1,2,3,4),(1,1,1,1),(1,1,2,2),(1,4,16,64)):
    b=run(c,60,rng); print(c,b[0]); 
    if c==(1,2,3,4) and len(b)>1:
        W=b[1]; V=S@W; c=np.array(c,float); u=rng.normal(size=(200000,3)); u/=((c*(u@L.T)**4).sum(1)**.25)[:,None]
        print(' vertices',V.tolist(),'\n check: min barycentric coord on 2e5 boundary points',((1+u@np.linalg.inv(W)@S.T)/4).min(),'; max F(v)^(1/4)',((c*(V@L.T)**4).sum(1).max())**.25)
