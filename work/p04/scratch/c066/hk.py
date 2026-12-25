"""H_k(q) of arXiv:2606.01919 eq (30): location and size of the least coefficient, and which l gives trouble."""
import numpy as np
def gb_all(k,js):
    # Gaussian binomials [k;j] via q-Pascal, python ints as object arrays
    pass
from functools import lru_cache
import sys
def row(prev,k):
    cur=[None]*(k+1)
    for j in range(k+1):
        d=j*(k-j); a=np.zeros(d+1,dtype=object)
        if j<k: p=prev[j]; a[:len(p)]+=p         # [k-1;j]
        if j>0: p=prev[j-1]; a[k-j:k-j+len(p)]+=p # q^{k-j}[k-1;j-1]
        cur[j]=a
    return cur
r=[np.array([1],dtype=object)]
for k in range(1,61):
    r=row(r,k)
    D=max(2*l*(l+1)+2*l*(k-2*l) for l in range(0,k//2+1)); D=max([D]+[l*(8*l+3)+4*l*(k-4*l) for l in range(k//4+1)])
    P=np.zeros(D+1,dtype=object);M=P.copy()
    for l in range(1,k//2+1): s=2*l*(l+1); P[s:s+len(r[2*l])]+=r[2*l]
    for l in range(1,k//4+1): s=l*(8*l+3); M[s:s+len(r[4*l])]+=r[4*l]
    H=P-M
    neg=[i for i in range(D+1) if H[i]<0]
    lo=[i for i in range(D+1) if P[i]>0]
    rat,arg=max((M[i]/P[i],i) for i in lo) if lo else (0,0)
    mn=min([(H[i],i) for i in range(4,D-2)] or [0])
    if k>=17 and k%4==3 or 17<=k<=20 : print(k,'deg',D,'neg',neg[:6],'max M/P %.4f at %d'%(rat,arg),'min',mn, 'H tail',list(H[-6:]),flush=True)
