# "Potential" LP.  alpha_s in simplex, s in {+-1}^n.  Unknown v in simplex, p^(i)_s>=0, t:
#   sum_{s_i=e} p^(i)_s alpha_s,k s_k = e v_i delta_ik ;  1/2 sum_s p^(i)_s alpha_s,k <= v_k + t  (k!=i).   min t.
# Claim(n): t<=0 for all alpha.  Claim(n) => sum 1/W_i >= 1.  Adversarial maximisation of t over alpha.
import numpy as np, sys, itertools, time
from scipy.optimize import linprog, minimize
import scipy.sparse as sp
n=int(sys.argv[1]); T=float(sys.argv[2]); rng=np.random.default_rng(int(sys.argv[3]))
S=np.array(list(itertools.product([1,-1],repeat=n)),float); m=len(S); N=n*m+n+1
def lp(a):
    Aeq=[];beq=[];Aub=[];eqi=[];ubi=[]
    for i in range(n):
        for e in (1,-1):
            f=np.where(S[:,i]==e)[0]
            for k in range(n):
                r=np.zeros(N); r[i*m+f]=a[f,k]*S[f,k]
                if k==i: r[n*m+i]=-e
                Aeq.append(r);beq.append(0);eqi.append((i,e,k))
        for k in range(n):
            if k!=i:
                r=np.zeros(N); r[i*m:i*m+m]=a[:,k]/2; r[n*m+k]=-1; r[-1]=-1; Aub.append(r); ubi.append((i,k))
    r=np.zeros(N); r[n*m:n*m+n]=1; Aeq.append(r); beq.append(1)
    c=np.zeros(N); c[-1]=1
    r=linprog(c,A_ub=np.array(Aub),b_ub=np.zeros(len(Aub)),A_eq=np.array(Aeq),b_eq=beq,bounds=[(0,None)]*(N-1)+[(None,None)],method='highs')
    if r.status!=0: return None,None
    g=np.zeros((m,n)); p=r.x[:n*m].reshape(n,m)
    for (i,e,k),y in zip(eqi,r.eqlin.marginals):
        f=S[:,i]==e; g[f,k]-=y*p[i,f]*S[f,k]
    for (i,k),y in zip(ubi,r.ineqlin.marginals): g[:,k]-=y*p[i]/2
    return r.fun,g
def obj(x):
    x=x.reshape(m,n); e=np.exp(x-x.max(1,keepdims=True)); a=e/e.sum(1,keepdims=True)
    t,g=lp(a)
    if t is None: return 1.,np.zeros(m*n)
    return -t,-(a*(g-(g*a).sum(1,keepdims=True))).ravel()
if __name__=="__main__":
    t0=time.time(); R=[];O=[]; big=-9
    while time.time()-t0<T:
        x=rng.normal(size=m*n)*rng.choice([.3,1,2,4,7]); R.append(-obj(x)[0])
        for _ in range(3):
            r=minimize(obj,x,jac=True,method='L-BFGS-B',options=dict(maxiter=100)); x=r.x+1e-2*rng.normal(size=m*n)
        O.append(-r.fun)
        if O[-1]>big: big=O[-1]; bx=r.x
    print(n,len(R),'random max',max(R),'optimised max',max(O),'median',np.median(O),'violations',sum(np.array(R+O)>1e-7))
    e=np.exp(bx.reshape(m,n)-bx.reshape(m,n).max(1,keepdims=True)); print(np.round(e/e.sum(1,keepdims=True)*S,4)[:8])
