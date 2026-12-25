"""Bipartite graphs with k 'left' vertices and right vertices of neighbourhood S with real multiplicity m_S.
Random proper q-colouring; the conjecture (single twisted edge via a degree-2 right vertex) forces P(x1=x2)>=1/q.
Minimise q*P(x1=x2) over m."""
import numpy as np,sys,itertools
from scipy.optimize import minimize
k,q,runs,seed=map(int,sys.argv[1:5]); rng=np.random.default_rng(seed)
parts=[]
def rec(i,a,b):
    if i==k: parts.append(tuple(a)); return
    for c in range(min(b+1,q)): rec(i+1,a+[c],max(b,c+1))
rec(0,[],0)
parts=np.array(parts); n=len(parts)
ff=np.array([np.prod([q-i for i in range(p.max()+1)]) for p in parts],float)
subs=[S for r in range(2,k+1) for S in itertools.combinations(range(k),r)]
A=np.array([[len(set(p[list(S)])) for S in subs] for p in parts])
free=q-A
eq=(parts[:,0]==parts[:,1])
big=np.array([len(S)>=q for S in subs])
L=np.log(np.maximum(free,1)/q)
best=9
for t in range(runs):
    hard=big&(rng.random(len(subs))<rng.random()*rng.random()*1.5)
    use=hard|~big
    ok=~((free==0)&hard).any(1)
    if not (ok&eq).any(): print("ZERO",[subs[i] for i in np.where(hard)[0]]);continue
    if not (ok&~eq).any(): continue
    l0=np.log(ff[ok]); LL=L[ok][:,use]; e=eq[ok]; h=hard[use]
    def f(m):
        w=l0+LL@m; w-=w.max(); w=np.exp(w)
        a=w[e].sum(); z=w.sum(); a=max(a,1e-300);b=max(z-a,1e-300)
        ga=(w[e]@LL[e])/a; gb=(w[~e]@LL[~e])/b
        return np.log(a/b*(q-1)), ga-gb
    x0=rng.exponential(rng.choice([.3,1,4]),use.sum())*(rng.random(use.sum())<rng.random())+h
    r=minimize(f,x0,jac=True,method='L-BFGS-B',bounds=[(1.0 if hh else 0,60) for hh in h],options=dict(maxiter=300))
    if r.fun<best-1e-9:
        best=r.fun; print(t,"min log odds ratio",best,[(subs[i],round(v,3)) for i,v in zip(np.where(use)[0],r.x) if v>1e-6],flush=True)
print("final",k,q,best)
