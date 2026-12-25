"""Rectangle tests for E(i,j)=Z(x_0=i,x_1=j) in a FLAT cover with sorted lists/fields (same-side pair 0,1 on the left, label 0 best).
minimise (E_ik+E_jl)/(E_il+E_jk) for i<j,k<l; report those rectangles that can go below 1."""
import numpy as np,sys,itertools,time
from scipy.optimize import minimize
k,q,secs,seed=map(int,sys.argv[1:5]); rng=np.random.default_rng(seed)
X=np.array(list(itertools.product(range(q),repeat=k)))
types=[(S,l) for r in range(1,k+1) for S in itertools.combinations(range(k),r) for l in range(1,q+1) if not(r==1 and l==q)]
A=np.array([[l-len({a for a in x[list(S)] if a>=q-l}) for S,l in types] for x in X])
hard=(A==0).any(0)
rect=[(i,j,a,b) for i,j in itertools.combinations(range(q),2) for a,b in itertools.combinations(range(q),2)]
best={r:0 for r in rect};arg={}
t0=time.time()
while time.time()-t0<secs:
  for R in rect:
    i,j,a,b=R
    pos=((X[:,0]==i)&(X[:,1]==a))|((X[:,0]==j)&(X[:,1]==b)); neg=((X[:,0]==i)&(X[:,1]==b))|((X[:,0]==j)&(X[:,1]==a))
    use=np.where(hard,rng.random(len(types))<rng.random()**2*.6,rng.random(len(types))<rng.random())
    ok=~((A==0)&use).any(1)
    if not (ok&neg).any() or not use.any(): continue
    if not (ok&pos).any(): best[R]=-99;continue
    L=np.log(np.maximum(A[ok][:,use],1)/q);p=pos[ok].astype(float);n=neg[ok].astype(float);h=hard[use]
    def f(t):
        w=L@t;w=np.exp(w-w.max());x=(w*p).sum()+1e-300;y=(w*n).sum()+1e-300
        return np.log(x/y),(w*p)@L/x-(w*n)@L/y
    t=rng.exponential(rng.choice([.3,1,4]),use.sum())+h
    r=minimize(f,t,jac=True,method='L-BFGS-B',bounds=[(1. if x else 0.,25) for x in h],options=dict(maxiter=100))
    if r.fun<best[R]-1e-9: best[R]=r.fun
for R in rect: print(R,"min log ratio %.4f"%best[R], "aligned-min" if R[0]==R[2] else "")
