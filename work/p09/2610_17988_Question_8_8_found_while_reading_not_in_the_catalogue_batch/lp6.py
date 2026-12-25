# scale-free LP with polynomiality: variables h_0..h_n>=0, g_0..g_n (free), H=(1+t)^{p-q} g>=0, (1+t)^p h>=(1+t)^p |g|,
# normalise [h_m]_i=1, maximise +-[g_m]_i.  Claim holds iff max<=1.
import sys, numpy as np
from math import comb
from fractions import Fraction
from scipy.optimize import linprog
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def pw(a,k):
    r=[1]
    for _ in range(k): r=mul(r,a)
    return r
def run(p,q,m,extra=0):
    n=p+q-1;N=n+1
    J=[1]*m;S=[(-1)**j for j in range(m)]
    A=pw(J,p+q); B=mul(pw(J,p),pw(S,q))
    P1=pw([1,1],p); Pd=pw([1,1],p-q)
    rows=[]
    for k in range(n+p+1):
        r=[P1[k-j] if 0<=k-j<=p else 0 for j in range(N)]
        rows.append([-x for x in r]+r); rows.append([-x for x in r]+[-x for x in r])
    for k in range(n+p-q+1):
        rows.append([0]*N+[-(Pd[k-j]) if 0<=k-j<=p-q else 0 for j in range(N)])
    out=[]
    for i in range(1,n+1):
        sc=[float(A[m*i-j]) if 0<=m*i-j<len(A) else 0 for j in range(N)]
        s=[1/x if x>0 else 1.0 for x in sc]
        s=[1/ (x if x>0 else 1.0) for x in sc]
        G=np.array([[float(x)*s[j%N] for j,x in enumerate(r)] for r in rows]); G/=np.abs(G).max(axis=1,keepdims=True)
        Aeq=np.array([[ (1.0 if sc[j]>0 else 0.0) for j in range(N)]+[0]*N])
        for sg in (1,-1):
            c=[0]*N+[-sg*float(B[m*i-j])*s[j] if 0<=m*i-j<len(B) else 0 for j in range(N)]
            r=linprog(c,A_ub=G,b_ub=np.zeros(len(G)),A_eq=Aeq,b_eq=[1],bounds=[(0,None)]*N+[(None,None)]*N,method='highs')
            out.append((i,sg,round(-r.fun,4) if r.status==0 else r.status))
    return out
if __name__=='__main__':
    for m in (3,5):
      for q in (1,2,3):
        for p in range(q+1,17):
          o=run(p,q,m); b=max(o,key=lambda x:x[2]); print(m,p,q,'max',b,[x for x in o if x[2]>1][:8],flush=True)
