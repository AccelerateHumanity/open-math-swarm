# sample apex-labelled structures (0 acute, else obtuse apex index) on n points; canonical under S_n
import numpy as np, itertools, sys
from collections import Counter
rng=np.random.default_rng(int(sys.argv[2])); n=int(sys.argv[1]); B=int(sys.argv[3])
T=list(itertools.combinations(range(n),3)); idx={t:i for i,t in enumerate(T)}
perms=list(itertools.permutations(range(n)))
def gen():
    k=rng.integers(0,5)
    if k==0: return rng.normal(size=(n,2))
    if k==1:
        th=rng.uniform(0,2*np.pi,n); return np.c_[np.cos(th),np.sin(th)]*(1+rng.normal(size=(n,1))*10**rng.uniform(-4,0))
    P=np.zeros((n,2)); # recursive clusters
    def rec(I,s,c):
        if len(I)==1: P[I[0]]=c; return
        m=rng.integers(2,len(I)+1); a=rng.integers(0,m,len(I))
        if len(set(a))==1: a[0]=(a[0]+1)%m
        th=rng.uniform(0,2*np.pi); asp=10**rng.uniform(-3,0)
        R=np.array([[np.cos(th),-np.sin(th)],[np.sin(th),np.cos(th)]])
        for j in set(a):
            J=[I[i] for i in range(len(I)) if a[i]==j]
            rec(J,s*10**rng.uniform(-2.5,-.5),c+s*(R@(rng.normal(size=2)*[1,asp])))
    rec(list(range(n)),1.0,np.zeros(2)); return P
def struct(P):
    s=[]
    for a,b,c in T:
        l=0
        for v,x,y in((a,b,c),(b,a,c),(c,a,b)):
            if np.dot(P[x]-P[v],P[y]-P[v])<0: l=v+1
        s.append(l)
    return tuple(s)
def canon(s):
    best=None
    for p in perms:
        r=[0]*len(T)
        for i,t in enumerate(T):
            r[idx[tuple(sorted(p[v] for v in t))]]=0 if s[i]==0 else p[s[i]-1]+1
        r=tuple(r)
        if best is None or r<best: best=r
    return best
C=Counter(); seen={}
for _ in range(B):
    s=struct(gen())
    if s not in seen: seen[s]=canon(s)
    C[seen[s]]+=1
print(n,len(C)); 
if n==4:
    # all K4-containing-obtuse classes
    allc=set(canon(tuple(0 if q==0 else t[q-1]+1 for q,t in zip(l,T))) for l in itertools.product(range(4),repeat=4))
    print("all",len(allc))
    for c in sorted(allc): print(c,C[c])
else: print(sorted(C.values())[:30])
