# Stronger statement test: exists v>0 and fibre-balanced nu^(i) with E_ik <= v_k/v_i for all i,k ?
# prints max over random alpha of  min_v max_i G_i(v)  (statement holds iff <= 1)
import numpy as np, sys, itertools, time
from scipy.optimize import linprog, minimize
n=int(sys.argv[1]); T=float(sys.argv[2]); rng=np.random.default_rng(int(sys.argv[3]))
S=np.array(list(itertools.product([1,-1],repeat=n)),float); m=len(S)
def G(a,lv):
    v=np.exp(np.r_[0,lv]); b=a*v   # rescale coords so that target E<=1 (alpha_k -> alpha_k v_k', relabelled v)
    worst=0
    for i in range(n):
        # variables nu (m), t ; min t ; fibre sums = +-e_i ; 1/2 sum nu b_k <= t
        Aeq=[];beq=[]
        for sg in (1,-1):
            f=(S[:,i]==sg)
            for k in range(n):
                Aeq.append(np.r_[f*b[:,k]*S[:,k],0]); beq.append(sg if k==i else 0)
        Aub=[np.r_[b[:,k]/2,-1] for k in range(n)]
        r=linprog(np.r_[np.zeros(m),1],A_ub=Aub,b_ub=np.zeros(n),A_eq=Aeq,b_eq=beq,method='highs')
        if r.status!=0: return 1e6
        worst=max(worst,r.fun)
    return worst
def g(a):
    best=9e9
    for q in range(3):
        r=minimize(lambda l:np.log(G(a,l)),rng.normal(size=n-1)*q,method='Nelder-Mead',options=dict(xatol=1e-7,fatol=1e-10,maxiter=400))
        best=min(best,np.exp(r.fun))
        if best<1+1e-7: break
    return best
t=time.time(); res=[]
while time.time()-t<T:
    c=rng.integers(3)
    if c==0: a=rng.dirichlet(np.ones(n),size=m)
    elif c==1: a=rng.dirichlet(np.ones(n)*.2,size=m)
    else: a=np.eye(n)[rng.integers(n,size=m)]+10.**(-rng.uniform(1,3))*rng.random((m,n)); a/=a.sum(1,keepdims=True)
    x=g(a); res.append((x,c))
    if x==max(r[0] for r in res): ba=a
r=np.array(res); print(n,len(r),'max',r[:,0].max(),'viol',(r[:,0]>1+1e-5).sum(),[ (c,(r[r[:,1]==c,0]>1+1e-5).mean()) for c in range(3)],np.quantile(r[:,0],[.1,.5,.9])); print(np.round(ba*S,4))
