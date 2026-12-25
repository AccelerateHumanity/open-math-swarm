# prune rigid supports by domination maps f: S -> s-sets (cover preserving, strict); then min ET numerically on the rest
import sys, itertools, numpy as np
from scipy.optimize import minimize
b=int(sys.argv[1]); s=7-b
Sets=[sum(1<<i for i in c) for c in itertools.combinations(range(7),b)]
Dr=[127^m for m in Sets]
fams=[[Dr[i] for i in range(35) if m>>i&1] for m in map(int,open(f"{sys.path[0]}/rigid_b{b}.txt"))]
name=lambda D:"".join(str(i+1) for i in range(7) if D>>i&1)
def unions(S):
    u=[0]
    for d in S: u+= [x|d for x in u]
    return u
def dominated(S):
    # returns 2 strict,1 weak only,0 none
    res=0
    n=len(S)
    for i,D in enumerate(S):
        rest=unions(S[:i]+S[i+1:])
        need={127&~x for x in rest if (x|D)==127}   # what D must cover
        req=0
        for x in need: req|=x
        unc=[127&~x for x in rest if (x|D)!=127]
        for D2 in Dr:
            if D2!=D and req&~D2==0:
                if any(x&~D2==0 for x in unc): return 2,(D,D2)
                res=1
    return res,None
sgn=np.array([(-1)**(bin(c).count('1')+1) for c in range(128)],float)
def ET(y,A):
    q=y@A; q=q/y.sum()
    with np.errstate(all='ignore'):
        return (sgn[1:]/(1-q[1:])).sum()
rng=np.random.default_rng(0)
cnt=[0,0,0]; out=[]
for S in fams:
    r,_=dominated(S); cnt[r]+=1
    if r==2: continue
    A=np.array([[1. if d&c==0 else 0. for c in range(128)] for d in S])
    best=9e9
    def f(z):
        y=np.exp(z-z.max()); y=np.maximum(y,1e-7); return ET(y/y.sum(),A)
    for t in range(6):
        z=minimize(f,rng.normal(size=len(S)),method='BFGS',options={'maxiter':300})
        if z.fun<best: best=z.fun; y=np.exp(z.x-z.x.max()); y/=y.sum()
    out.append((best,r,S,y))
print("total",len(fams),"none/weak/strict",cnt)
out.sort(key=lambda t:t[0])
from collections import Counter
print("sizes",Counter(len(o[2]) for o in out))
for o in out[:40]: print("%.6f"%o[0],o[1],[name(D)+":%.4f"%w for D,w in zip(o[2],o[3])])
print("interior-ish", sum(o[3].min()>1e-4 for o in out))
for o in out:
    if o[3].min()>1e-4: print("  %.6f"%o[0],o[1],[name(D)+":%.4f"%w for D,w in zip(o[2],o[3])])
