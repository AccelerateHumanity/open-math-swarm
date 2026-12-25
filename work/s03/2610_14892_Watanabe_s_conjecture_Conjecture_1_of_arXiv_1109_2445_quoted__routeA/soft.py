# effective balanced Potts model: same-side pairs ferro (J>=0), opposite pairs antiferro (J>=0)
# (a) twist: maximise log Z(twisted)-log Z(trivial). (b) marg: maximise log(q P(x_u=x_v)) for opposite u,v
import numpy as np, sys, time, itertools
from scipy.optimize import minimize
from scipy.special import logsumexp
seed=int(sys.argv[1]); T=float(sys.argv[2]); rng=np.random.default_rng(seed); t0=time.time()
best={}; cnt={}
while time.time()-t0<T:
    q=int(rng.choice([3,3,3,4,5])); n=int(rng.integers(4,{3:9,4:7,5:6}[q])); l=int(rng.integers(1,n))
    mode=rng.choice(['marg','twist'])
    X=np.array(list(itertools.product(range(q),repeat=n)),dtype=np.int8)
    E=[(i,j) for i in range(n) for j in range(i+1,n)]
    side=[0]*l+[1]*(n-l)
    sg=np.array([1. if side[i]==side[j] else -1. for i,j in E])
    F0=np.stack([(X[:,i]==X[:,j]) for i,j in E],1)*sg
    ub=float(rng.choice([1,4,12]))
    if mode=='twist':
        p=rng.random(); s=[rng.permutation(q) if rng.random()<p else np.arange(q) for _ in E]
        F1=np.stack([(s[k][X[:,i]]==X[:,j]) for k,(i,j) in enumerate(E)],1)*sg; c=0.
    else:
        keep=X[:,0]==X[:,n-1]; F1=F0[keep]; c=np.log(q)
    def f(K):
        a=F1@K; b=F0@K; la=logsumexp(a); lb=logsumexp(b)
        return -(la-lb+c), -(np.exp(a-la)@F1-np.exp(b-lb)@F0)
    for rep in range(4):
        K=rng.random(len(E))*ub*(rng.random(len(E))<rng.random())
        r=minimize(f,K,jac=True,method='L-BFGS-B',bounds=[(0,ub)]*len(E),options={'maxiter':200})
        k=(q,n,mode); cnt[k]=cnt.get(k,0)+1
        if -r.fun>best.get(k,-9):
            best[k]=-r.fun
            if -r.fun>1e-7: print('POS',k,l,ub,-r.fun,np.round(r.x,3).tolist(),[x.tolist() for x in s] if mode=='twist' else '',E,flush=True)
for k in sorted(best): print(k,cnt[k],best[k])
