# count model: factorization classes of a in H={0}∪I, I ⊂ N^s upward closed,
# coded by n = counts of atom types (min(u,T)); distance proxy |n-n'|^+ .
import itertools, sys, random
import numpy as np
from scipy.sparse.csgraph import minimum_spanning_tree
def setup(gens, s):
    T = max(max(g[i]+h[i] for i in range(s)) for g in gens for h in gens)
    def inI(x): return any(all(x[i]>=g[i] for i in range(s)) for g in gens)
    def inII(x): return any(all(x[i]>=g[i]+h[i] for i in range(s)) for g in gens for h in gens)
    types=[t for t in itertools.product(range(T+1),repeat=s) if inI(t) and not inII(t)]
    S=[frozenset(j for j in range(s) if t[j]==T) for t in types]
    return T,types,S
def feasible(a,k,types,S,s,cap):
    res=[]; m=len(types)
    n=[0]*m
    def rec(i,left,rem,cov):
        if len(res)>cap: return
        if i==m:
            if left==0 and all(rem[j]==0 or j in cov for j in range(s)): res.append(tuple(n))
            return
        t=types[i]
        mx=left
        for j in range(s):
            if t[j]>0: mx=min(mx,rem[j]//t[j])
        for c in range(mx+1):
            n[i]=c
            rec(i+1,left-c,tuple(rem[j]-c*t[j] for j in range(s)), cov|S[i] if c>0 else cov)
        n[i]=0
    rec(0,k,tuple(a),frozenset())
    return res
def bottleneck(P):
    if len(P)<=1: return 0
    X=np.array(P,dtype=np.int32)
    D=np.abs(X[:,None,:]-X[None,:,:]).sum(axis=2)//2
    # MST over complete graph; weight 0 impossible (distinct), use D
    mst=minimum_spanning_tree(D.astype(float))
    return int(mst.toarray().max())
if __name__=="__main__":
    gens=eval(sys.argv[1]); s=len(gens[0]); M=int(sys.argv[2])
    T,types,S=setup(gens,s)
    print("T",T,"types",len(types))
    best=0
    for a in itertools.product(range(M+1),repeat=s):
        for k in range(2, sum(a)//1+1):
            P=feasible(a,k,types,S,s,3000)
            if len(P)>3000 or not P: continue
            b=bottleneck(P)
            if b>best: best=b; print(a,k,b,len(P),flush=True)
    print("best",best)
