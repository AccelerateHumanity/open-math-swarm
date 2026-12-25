import numpy as np
from sympy import isprime
N=1200;P=np.array([isprime(k) for k in range(2*N+3)],dtype=float)
bad=[];mingap=1e9
for n in range(1,N+1):
    i=np.arange(1,n+1);M=P[i[:,None]+i[None,:]]
    w=np.linalg.eigvalsh(M);o=w[np.argsort(-abs(w))]
    s=np.sign(o);ok=all(s[k]==(-1)**k for k in range(n))
    a=np.sort(abs(w));g=min(a[0],np.min(np.diff(a))) if n>1 else a[0]
    if n>=24: mingap=min(mingap,g)
    if not ok: bad.append(n)
print("fail n:",bad);print("min gap n>=24",mingap)
