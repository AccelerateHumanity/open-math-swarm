"""Test of the apex statement: flat G' (k left vertices with prefix lists, right vertices with nbhd S and suffix list of size l, real mult>=0),
one extra right vertex v with d neighbours 0..d-1 attached through arbitrary permutations and a list S of size m.
Maximise log[ sum_c F(r(c)) / sum_{top m} F(c,..,c) ]."""
import numpy as np,sys,itertools,time
from scipy.optimize import minimize
k,q,d,secs,seed=map(int,sys.argv[1:6]); rng=np.random.default_rng(seed)
X=np.array(list(itertools.product(range(q),repeat=k)))
types=[(S,l) for r in range(1,k+1) for S in itertools.combinations(range(k),r) for l in range(1,q+1) if not(r==1 and l==q)]
def fr(S,l): return np.array([l-len({a for a in x[list(S)] if a>=q-l}) for x in X])
A=np.array([fr(S,l) for S,l in types]).T
perms=list(itertools.permutations(range(q)))
t0=time.time();best=-9;runs=0;viol=0;near=[]
while time.time()-t0<secs:
    runs+=1
    lists=[q if rng.random()<.8 else rng.integers(1,q+1) for _ in range(k)]
    okx=np.all(X<np.array(lists),axis=1)
    hard=(A==0).any(0)
    use=np.where(hard,rng.random(len(types))<rng.random()**2*.6,rng.random(len(types))<rng.random())
    okx&=~((A==0)&use).any(1)
    if okx.sum()<2: continue
    m=rng.integers(1,q+1)
    rs=[perms[rng.integers(len(perms))] for _ in range(d)]
    n1=sum(np.all([X[:,u]!=rs[u][c] for u in range(d)],axis=0) for c in range(m))[okx].astype(float)
    n0=sum(np.all([X[:,u]!=c for u in range(d)],axis=0) for c in range(q-m,q))[okx].astype(float)
    if (n1<=n0).all() or use.sum()==0: continue
    L=np.log(np.maximum(A[okx][:,use],1)/q); h=hard[use]
    def f(t):
        w=L@t; w=np.exp(w-w.max()); a=(w*n1).sum()+1e-300; b=(w*n0).sum()+1e-300
        return np.log(b/a), (w*n0)@L/b-(w*n1)@L/a
    t=rng.exponential(rng.choice([.3,1,4]),use.sum())+h
    v0=f(t)[0]
    r=minimize(f,t,jac=True,method='L-BFGS-B',bounds=[(1. if x else 0.,40) for x in h],options=dict(maxiter=150))
    if -r.fun>best+1e-9:
        best=-r.fun
        print(runs,"best log ratio",best,"m",m,"rs",rs,"lists",[int(x) for x in lists],[(types[i],round(float(z),2)) for i,z in zip(np.where(use)[0],r.x) if z>1e-6],flush=True)
print("final",k,q,d,runs,best)
