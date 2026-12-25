import numpy as np, networkx as nx, sys
def delta(facets,N):
    S=np.arange(1<<N,dtype=np.int64)
    bad=np.zeros(1<<N,bool)
    for F in facets: bad|=(S&F)==F
    face=~bad
    maxi=face.copy()
    for b in range(N):
        T=S|(1<<b); m=(S>>b)&1==0
        maxi[m]&=~face[T[m]]
    return sorted(int(x) for x in S[maxi])
def is_dumbbell(f,n,m,N):
    if any(bin(x).count('1')!=2 for x in f): return False
    G=nx.Graph([tuple(i for i in range(N) if x>>i&1) for x in f])
    return G.number_of_nodes()==N and nx.is_isomorphic(G,H)
for n in range(2,8):
  for m in range(n,8):
    N=n+m
    if N>13: continue
    A=list(range(n));B=list(range(n,N))
    edges=[(1<<a)|(1<<b) for i,a in enumerate(A) for b in A[i+1:]]+[(1<<a)|(1<<b) for i,a in enumerate(B) for b in B[i+1:]]+[1|(1<<n)]
    H=nx.Graph([tuple(i for i in range(N) if x>>i&1) for x in edges])
    f=edges; t=0; sizes=[]
    while True:
        f=delta(f,N); t+=1; sizes.append(len(f))
        if is_dumbbell(f,n,m,N) or t>60: break
    print(n,m,t,n+m+2,sizes,flush=True)
