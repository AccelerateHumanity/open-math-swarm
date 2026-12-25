"""Test stronger form S: sum top-k eig of (L - 1/2 diag min(d_i,k)) <= m + k/2  (it implies Conj 7.1)."""
import numpy as np, networkx as nx, random, sys, time
from networkx.generators.atlas import graph_atlas_g
def slacks(A):
    n=len(A); d=A.sum(1); m=d.sum()/2; L=np.diag(d)-A
    ds=np.sort(d)[::-1]; ev=np.cumsum(np.linalg.eigvalsh(L)[::-1])
    c=[];s=[]
    for k in range(1,n+1):
        c.append(m+k/2+np.minimum(ds[:k],k).sum()/2-ev[k-1])
        s.append(m+k/2-np.sort(np.linalg.eigvalsh(L-np.diag(np.minimum(d,k))/2))[::-1][:k].sum())
    return np.array(c),np.array(s)
worst=0
for g in graph_atlas_g()[1:]:
    A=nx.to_numpy_array(g); c,s=slacks(A)
    if s.min()<worst-1e-9: worst=s.min(); print("atlas S",g.edges(),s.argmin()+1,worst)
    assert c.min()>-1e-9
print("atlas done",worst)
t0=time.time(); best=(9,9)
while time.time()-t0<150:
    n=random.randint(6,16); p=random.random(); A=np.triu(np.random.rand(n,n)<p,1).astype(float);A=A+A.T
    c,s=slacks(A);f=s.min();fc=c.min();bad=0
    # avoid trivial: minimise s over nontrivial k where slack>1e-6 is not required
    while bad<150:
        B=A.copy()
        for _ in range(random.randint(1,3)):
            i,j=random.sample(range(n),2);B[i,j]=B[j,i]=1-B[i,j]
        c2,s2=slacks(B)
        if s2.min()<=f: 
            bad=0 if s2.min()<f-1e-9 else bad+1
            A=B;f=s2.min();fc=min(fc,c2.min())
        else: bad+=1
    if fc<-1e-9: print("CONJ FAILS",n,A.tolist())
    if f<best[0]-1e-9: best=(f,n); print("S min",f,n,int(A.sum()/2),sorted(A.sum(1)),s2.argmin()+1,flush=True)
print("done",best)
