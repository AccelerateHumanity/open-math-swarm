import numpy as np,sys,time
from sympy import isprime
lo,hi=int(sys.argv[1]),int(sys.argv[2])
P=np.array([isprime(k) for k in range(2*hi+3)],dtype=float)
t=time.time()
for n in range(lo,hi+1):
    i=np.arange(1,n+1);M=P[i[:,None]+i[None,:]]
    w=np.linalg.eigvalsh(M);o=w[np.argsort(-abs(w))]
    ab=abs(o);bad=[k for k in range(n) if np.sign(o[k])!=(-1)**k]
    near=[(k,ab[k]-ab[k+1]) for k in range(n-1) if ab[k]-ab[k+1]<1e-9]
    if bad or near or ab[-1]<1e-9: print(n,"bad",bad[:3],"near",near[:3],"minabs",ab[-1],flush=True)
    if n%100==0: print("at",n,time.time()-t,flush=True)
