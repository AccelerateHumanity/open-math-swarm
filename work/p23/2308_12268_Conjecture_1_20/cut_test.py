# greedy: max G such that for every cut, G∩box is independent in K^box/⊗U_i, U_i codim m-1 generic
import random,sys
from itertools import combinations
from math import comb
from collections import Counter
from matroid_test import det,p
import numpy as np
n,r,m,trials=map(int,sys.argv[1:5])
k=m-1
# vectors: coordinate x in block i -> phi_i(x) in K^k plus identity; quotient K^box/⊗U_i: use basis: pick map x-> (phi(x), pi(x)), generic basis change g_i of K^{I_i}
S=list(combinations(range(n),r))
cuts=[c for c in combinations(range(1,n),r-1)]
C=[]
import itertools
for c in cuts:
    b=[0,*c,n];I=[range(b[i],b[i+1]) for i in range(r)]
    if min(map(len,I))<=k: continue
    g=[{x:[random.randrange(p) for _ in Ii] for x in Ii} for Ii in I]
    T=[t for t in itertools.product(*[range(len(Ii)) for Ii in I]) if min(t)<k]
    C.append((I,g,T))
def vecs(Cj,e):
    I,g,T=Cj
    if not all(e[i] in I[i] for i in range(r)):return None
    V=[g[i][e[i]] for i in range(r)]
    out=np.array(V[0],dtype=np.int64)
    for i in range(1,r): out=np.multiply.outer(out,np.array(V[i],dtype=np.int64))%p
    return np.array([out[t] for t in T],dtype=np.int64)
VV=[{e:vecs(Cj,e) for e in S} for Cj in C]
st=Counter()
for t in range(trials):
    o=S[:];random.shuffle(o)
    if t%2:
        w=[random.random() for _ in range(n)];z=random.choice([.1,.5,1,2]);o.sort(key=lambda s:sum(w[x] for x in s)+random.random()*z)
    B=[[] for _ in C];G=[]
    for e in o:
        new=[];ok=True
        for j in range(len(C)):
            v=VV[j][e]
            if v is None: continue
            v=v.copy()
            for piv,row in B[j]:
                if v[piv]: v=(v-v[piv]*row)%p
            nz=np.nonzero(v)[0]
            if len(nz)==0: ok=False;break
            pv=int(nz[0]);new.append((j,pv,v*pow(int(v[pv]),-1,p)%p))
        if ok:
            G.append(e)
            for j,pv,v in new:B[j].append((pv,v))
    st[len(G)]+=1
print(n,r,m,"bound",comb(n,r)-comb(max(0,n-r*k),r),sorted(st.items()))
