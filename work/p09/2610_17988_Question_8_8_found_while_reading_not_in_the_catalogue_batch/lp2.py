# LP as lp.py plus: beta_0=0, alpha_0>=0, alpha_1,beta_1>=0. Prints failing (coef,index) and the extremal ray
import numpy as np, sys
from scipy.optimize import linprog
from math import comb
def pw(a,k):
    r=np.array([1.]); 
    for _ in range(k): r=np.convolve(r,a)
    return r
def mat(c,N):
    M=np.zeros((N+len(c)-1,N))
    for j in range(N): M[j:j+len(c),j]=c
    return M
for p in range(2,9):
  for q in range(1,p):
    n=p+q-1;N=n+1
    for m in (3,5):
      M1=mat(pw([1,1],p),N); Z=np.zeros_like(M1)
      J=pw([1.]*m,p); Sq=pw([1.]*m,q); par=np.arange(len(Sq))%2
      MA=mat(np.convolve(J,Sq*(1-par)),N)[::m]; MB=mat(np.convolve(J,Sq*par),N)[::m]
      G=-np.vstack([np.hstack([M1,Z]),np.hstack([Z,M1]),np.hstack([np.eye(N),np.eye(N)])])
      B=[(-1,1)]*(2*N); B[0]=(0,1);B[1]=(0,1);B[N]=(0,0);B[N+1]=(0,1)
      bad=[]
      for nm,R in (('anti',np.hstack([MB,MA])),('inv',np.hstack([MA,MB]))):
        for i,row in enumerate(R):
          s=np.abs(row).max()
          if s==0: continue
          r=linprog(row/s,A_ub=G/np.abs(G).max(axis=1,keepdims=True),b_ub=np.zeros(len(G)),bounds=B,method='highs')
          if r.fun<-1e-7:
            bad.append((nm,i,round(r.fun,6)))
            if p<=4: print('   ',nm,i,'inv',np.round(r.x[:N],3),'anti',np.round(r.x[N:],3))
      print(p,q,m,bad,flush=True)
