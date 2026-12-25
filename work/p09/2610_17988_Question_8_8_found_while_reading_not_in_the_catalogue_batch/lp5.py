# termwise test (no polynomiality): h,H>=0 series, (1+t)^p h >= (1+t)^q H coefficientwise.
# is [t^{mi}] h J^{p+q} >= |[t^{mi}] J^p S^q (1+t)^{q-p} H| ?   largest I such that true for all i<=I vs (p+q)/2
import sys
from math import comb
import numpy as np
from scipy.optimize import linprog
def ser(a,b,D):
    r=[0]*(D+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if i+j>D: break
                r[i+j]+=x*y
    return r
def pw(a,k,D):
    r=[1]+[0]*D
    for _ in range(k): r=ser(r,a,D)
    return r
def test(p,q,m,i,extra=False):
    D=m*i; d=p-q
    J=[1]*m; S=[(-1)**j for j in range(m)]
    JJ=pw(J,p+q,D); inv=[(-1)**j for j in range(D+1)]
    R=ser(ser(pw(J,p,D),pw(S,q,D),D),pw(inv,d,D),D)
    # find W>=0: W(1+t)^p<=JJ, W(1+t)^q>=|R| in degrees<=D ; maximize slack scaled by JJ
    n=D+1
    A1=np.zeros((n,n));A2=np.zeros((n,n))
    sc=[max(JJ[k],1) for k in range(n)]
    for k in range(n):
        for j in range(k+1):
            A1[k,j]=comb(p,k-j)*sc[j]/sc[k]
            A2[k,j]=-comb(q,k-j)*sc[j]/sc[k]
    out=[]
    for sg in (1,-1):
        b=[JJ[k]/sc[k] for k in range(n)]+[-sg*R[k]/sc[k] for k in range(n)]
        # elastic: allow violation s, minimize
        A=np.hstack([np.vstack([A1,A2]),-np.ones((2*n,1))])
        r=linprog([0]*n+[1],A_ub=A,b_ub=b,bounds=[(0,None)]*(n+1),method='highs')
        out.append(r.fun if r.status==0 else None)
    return out
if __name__=='__main__':
  for m in (3,5,7):
    for p in range(2,15 if m==3 else 9):
      for q in range(1,p):
        res=[]
        for i in range(1,(p+q)//2+1):
            o=test(p,q,m,i)
            if any(x is None or x>1e-9 for x in o): res.append((i,[None if x is None else float('%.2g'%x) for x in o]))
        print(m,p,q,'half',(p+q)//2,'fails',res,flush=True)
