"""Signed commutative relaxation: symmetric coupling pi on values grid with sum_j pi_ij x_j = -m_i x_i/t.
Maximise sum m_i (x_i+)^p - t^(p-1) sum m_i (x_i-)^p (sign=1) or the reverse. >0 = relaxation fails."""
import numpy as np, sys
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def run(t,p,sign,x):
    n=len(x); I,J=np.triu_indices(n); k=len(I); off=I!=J; r=np.arange(k)
    f=np.where(x>0,np.abs(x)**p,-t**(p-1)*np.abs(x)**p)
    if sign<0: f=np.where(x<0,np.abs(x)**p,-t**(p-1)*np.abs(x)**p)
    c=f[I]+f[J]*off
    R=np.r_[I,J[off],np.full(k,n)]; C=np.r_[r,r[off],r]
    V=np.r_[x[J]+x[I]/t,(x[I]+x[J]/t)[off],1+1.*off]
    A=coo_matrix((V,(R,C)),shape=(n+1,k)).tocsr(); b=np.zeros(n+1); b[n]=1
    s=linprog(-c,A_eq=A,b_eq=b,method="highs")
    return -s.fun,[(round(x[I[q]],3),round(x[J[q]],3),round(s.x[q],4)) for q in r if s.x[q]>1e-7]
for t in (1.5,2,3,5):
  for p in (2,2.2,2.5,3,4,6):
    for sign in (1,-1):
      g=np.arange(-20,21)/20*max(t,1)
      x=np.unique(np.round(np.r_[g,[-1,1,t,-t]],9)); v,sol=run(t,p,sign,x)
      print(t,p,sign,round(v,6),sol if v>1e-7 else "")
