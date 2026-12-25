import numpy as np
from sympy import isprime
import mpmath
n=818;P=np.array([isprime(k) for k in range(2*n+3)],dtype=float)
i=np.arange(1,n+1);M=P[i[:,None]+i[None,:]]
w=np.linalg.eigvalsh(M);o=w[np.argsort(-abs(w))]
for k in range(n):
    if np.sign(o[k])!=(-1)**k: print(k,o[max(0,k-3):k+3]);break
a=np.sort(abs(w));d=np.diff(a);j=np.argsort(d)[:5];print([(a[x],d[x]) for x in j]); print("min abs",a[0])
