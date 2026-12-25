# LP: does ((1+t)^p phi effective, phi polynomial of degree<=n) force phi_{mP} effective, m=3,5,7?
import numpy as np, sys
from scipy.optimize import linprog
def pw(a,k):
    r=np.array([1.]); 
    for _ in range(k): r=np.convolve(r,a)
    return r
def mat(c,N): # matrix of multiplication by c on polys with N coeffs
    M=np.zeros((N+len(c)-1,N))
    for j in range(N): M[j:j+len(c),j]=c
    return M
for p in range(2,10):
  for q in range(1,p):
    n=p+q-1;N=n+1
    for m in (3,5,7):
      M1=mat(pw([1,1],p),N); Z=np.zeros_like(M1)
      J=pw([1.]*m,p); Sq=pw([1.]*m,q)
      par=np.arange(len(Sq))%2
      MA=mat(np.convolve(J,Sq*(1-par)),N)[::m]; MB=mat(np.convolve(J,Sq*par),N)[::m]
      G=-np.vstack([np.hstack([M1,Z]),np.hstack([Z,M1]),np.hstack([np.eye(N),np.eye(N)])])
      bad=[]
      for nm,R in (('anti',np.hstack([MB,MA])),('inv',np.hstack([MA,MB]))):
        for i,row in enumerate(R):
          s=np.abs(row).max()
          if s==0: continue
          r=linprog(row/s,A_ub=G/np.abs(G).max(axis=1,keepdims=True),b_ub=np.zeros(len(G)),bounds=[(-1,1)]*(2*N),method='highs')
          if r.fun<-1e-7: bad.append((nm,i,round(r.fun,5)))
      print(p,q,m,bad,flush=True)
