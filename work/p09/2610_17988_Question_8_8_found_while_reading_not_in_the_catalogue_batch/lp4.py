# LP with sharper inputs, including H=(1+t)^(p-q) phi(sigma)>=0. f=max dim of F^sigma over obstructing F, e=f+1 (q<e<=p).
# (1+t)^e phi effective; alpha0=1,beta0=0; beta1>=e-q; alpha1>=0; alpha+beta>=0 
import numpy as np, sys
from scipy.optimize import linprog
def pw(a,k):
    r=np.array([1.]); 
    for _ in range(k): r=np.convolve(r,a)
    return r
def mat(c,N):
    M=np.zeros((N+len(c)-1,N))
    for j in range(N): M[j:j+len(c),j]=c
    return M
for p in range(2,10):
  for q in range(1,p):
   for e in range(q+1,p+1):
    n=p+q-1;N=n+1
    for m in (3,5):
      M1=mat(pw([1,1],e),N); Z=np.zeros_like(M1)
      J=pw([1.]*m,p); Sq=pw([1.]*m,q); par=np.arange(len(Sq))%2
      MA=mat(np.convolve(J,Sq*(1-par)),N)[::m]; MB=mat(np.convolve(J,Sq*par),N)[::m]
      MH=mat(pw([1,1],p-q),N)
      x=np.zeros((1,2*N)); x[0,0]=e-q; x[0,N+1]=-1
      G=-np.vstack([np.hstack([M1,Z]),np.hstack([Z,M1]),np.hstack([np.eye(N),np.eye(N)]),np.hstack([MH,-MH]),-x])
      B=[(-1,1)]*(2*N); B[0]=(0,1);B[1]=(0,1);B[N]=(0,0);B[N+1]=(0,1)
      bad=[]
      for nm,R in (('anti',np.hstack([MB,MA])),('inv',np.hstack([MA,MB]))):
        for i,row in enumerate(R):
          s=np.abs(row).max()
          if s==0: continue
          r=linprog(row/s,A_ub=G/np.abs(G).max(axis=1,keepdims=True),b_ub=np.zeros(len(G)),bounds=B,method='highs')
          if r.fun<-1e-7:
            bad.append((nm,i,round(r.fun,7)))
            if p+q<=-1: print('   ',nm,i,'inv',np.round(r.x[:N]/(r.x[0] or 1),2),'anti',np.round(r.x[N:]/(r.x[0] or 1),2))
      if bad: print(p,q,'e',e,'m',m,[b for b in bad],flush=True)
   print('done',p,q,flush=True)
