# Counterexample: 1<=m<n, [nm,nm+n] prime-free, so consecutive primes p<nm, nm+n<q,
# hence n<=q-p-2 and p<n(n-1)<=(g-2)(g-3), g=q-p. List such gaps and test them directly.
import numpy as np
N=10**9
s=np.ones(N//2,bool); s[0]=False   # index i <-> 2i+1
for i in range(1,int(N**.5)//2+1):
    if s[i]: s[2*i*(i+1)::2*i+1]=False
P=np.concatenate(([2],2*np.nonzero(s)[0]+1)).astype(np.int64)
g=np.diff(P); c=np.nonzero((g-2)*(g-3)>P[:-1])[0]
print("primes",len(P),"last",P[-1])
print("candidate gaps",[(int(P[i]),int(P[i+1])) for i in c])
bad=[]
for i in c:
    p,q=int(P[i]),int(P[i+1])
    for n in range(1,q-p-1):
        for m in range(1,n):
            if p<n*m and n*m+n<q: bad.append((n,m,p,q))
print("counterexamples",bad)
