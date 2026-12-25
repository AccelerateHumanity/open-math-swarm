"""Floating-point cross-check (own code) of the n=4 ratios: 8, 81/10, 648/79."""
import itertools, numpy as np
from math import factorial
def ratio(n,cuts):
    V=np.vstack([np.zeros(n),np.eye(n)]); P=[]
    for k in range(n+1):
        if k in cuts: P+=[cuts[k]*V[w]+(1-cuts[k])*V[k] for w in range(n+1) if w!=k]
        else: P.append(V[k])
    D=np.unique(np.round([p-q for p in P for q in P if np.abs(p-q).max()>1e-9],12),axis=0)
    U=[]
    it=itertools.combinations(range(len(D)),n)
    while True:
        I=np.array(list(itertools.islice(it,200000)))
        if len(I)==0: break
        M=D[I]; M=M[np.abs(np.linalg.det(M))>1e-9]
        u=np.linalg.solve(M,np.ones((len(M),n,1)))[:,:,0]
        U.append(np.unique(np.round(u[(u@D.T).max(1)<=1+1e-9],9),axis=0))
    U=np.unique(np.vstack(U),axis=0)
    U=np.array([u for u in U if tuple(u)>tuple(-u)])
    m=0
    it=itertools.combinations(range(len(U)),n)
    while True:
        I=np.array(list(itertools.islice(it,200000)))
        if len(I)==0: break
        m=max(m,np.abs(np.linalg.det(U[I])).max())
    vol=(1-sum(l**n for l in cuts.values()))/factorial(n)
    print(n,cuts,"dirs",len(D),"half-vertices",len(U),"maxdet",m,"ratio",1/(m*vol),flush=True)
ratio(3,{0:.5}); ratio(4,{}); ratio(4,{0:1/3}); ratio(4,{0:1/3,1:1/3}); print(648/79)
