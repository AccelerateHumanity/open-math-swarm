# Halfspaces sum_k a_{s,k} s_k y_k <= 1/2 (a_s in simplex, s in {-1,1}^n), y in R^n centred coordinates.
# mode full : W_i = width along axis i of the intersection Q of all 2^n halfspaces.
# mode fiber: max y_i uses only halfspaces with s_i=+1, min y_i only those with s_i=-1  (W_i can only grow).
# minimise sum 1/W_i over a.  Conjecture <=> minimum of mode full is >= 1.
import numpy as np, sys, itertools, time
from scipy.optimize import linprog, minimize
n=int(sys.argv[1]); mode=sys.argv[2]; T=float(sys.argv[3]); rng=np.random.default_rng(int(sys.argv[4]))
S=np.array(list(itertools.product([1,-1],repeat=n)),float); m=len(S)
def val(x):
    x=x.reshape(m,n); e=np.exp(x-x.max(1,keepdims=True)); a=e/e.sum(1,keepdims=True)
    G=np.zeros((m,n)); tot=0
    for i in range(n):
        W=0; g=np.zeros((m,n))
        for sg in (1,-1):
            idx=np.where(S[:,i]==sg)[0] if mode=='fiber' else np.arange(m)
            c=np.zeros(n); c[i]=-sg
            r=linprog(c,A_ub=(a*S)[idx],b_ub=np.full(len(idx),.5),bounds=[(None,None)]*n,method='highs')
            if r.status!=0: return 10.,np.zeros(m*n)
            W+=-r.fun; mu=-r.ineqlin.marginals
            g[idx]-=mu[:,None]*S[idx]*r.x[None]
        tot+=1/W; G-=g/W**2
    J=a*(G-(G*a).sum(1,keepdims=True))
    return tot,J.ravel()
t=time.time(); best=9; vals=[]
while time.time()-t<T:
    x=rng.normal(size=m*n)*rng.choice([.3,1,2,4])
    for _ in range(4):
        r=minimize(val,x,jac=True,method='L-BFGS-B',options=dict(maxiter=300)); x=r.x+1e-3*rng.normal(size=m*n)
        if r.fun<best: best=r.fun; bx=r.x
    vals.append(r.fun)
vals=np.array(vals)
print(n,mode,'starts',len(vals),'min',best,'frac<1-1e-6',(vals<1-1e-6).mean(),np.quantile(vals,[.1,.5,.9]))
e=np.exp(bx.reshape(m,n)); print(np.round(e/e.sum(1,keepdims=True)*S,4))
