# lp6 with (1+t)^e instead of (1+t)^p, plus phi_1 constraints: beta0=0, beta1>=(e-q)alpha0, alpha1>=0
import sys, numpy as np
from scipy.optimize import linprog
from lp6 import mul,pw
def run(p,q,e,m,show=False,ex=True):
    n=p+q-1;N=n+1
    J=[1]*m;S=[(-1)**j for j in range(m)]
    A=pw(J,p+q); B=mul(pw(J,p),pw(S,q)); P1=pw([1,1],e); Pd=pw([1,1],p-q)
    rows=[]
    for k in range(n+e+1):
        r=[P1[k-j] if 0<=k-j<=e else 0 for j in range(N)]
        rows.append([-x for x in r]+r); rows.append([-x for x in r]+[-x for x in r])
    for k in range(n+p-q+1):
        rows.append([0]*N+[-(Pd[k-j]) if 0<=k-j<=p-q else 0 for j in range(N)])
    if ex:
        z=[0]*(2*N); z[1]=-1; z[N+1]=1; z[0]=2*(e-q); rows.append(z)      # h1-g1>=2(e-q)h0
        z=[0]*(2*N); z[1]=-1; z[N+1]=-1; rows.append(z)
        z=[0]*(2*N); z[0]=1; z[N]=-1; rows.append(z)
    out=[]
    for i in range(1,n+1):
        sc=[float(A[m*i-j]) if 0<=m*i-j<len(A) else 0 for j in range(N)]
        s=[1/(x if x>0 else 1.0) for x in sc]
        G=np.array([[float(x)*s[j%N] for j,x in enumerate(r)] for r in rows]); G/=np.abs(G).max(axis=1,keepdims=True)
        Aeq=np.array([[ (1.0 if sc[j]>0 else 0.0) for j in range(N)]+[0]*N])
        for sg in (1,-1):
            c=[0]*N+[-sg*float(B[m*i-j])*s[j] if 0<=m*i-j<len(B) else 0 for j in range(N)]
            r=linprog(c,A_ub=G,b_ub=np.zeros(len(G)),A_eq=Aeq,b_eq=[1],bounds=[(0,None)]*N+[(None,None)]*N,method='highs')
            v=round(-r.fun,4) if r.status==0 else r.status
            out.append((i,sg,v))
            if show and v>1: 
                x=r.x*np.array(s*2); x/=max(x[0],1e-300) if x[0]>1e-12 else 1
                print('  i',i,sg,v,'h',['%.3g'%y for y in x[:N]],'g',['%.3g'%y for y in x[N:]])
    return out
if __name__=='__main__':
    m=3
    for q in (1,2):
      for p in range(6,14):
        for e in range(q+1,p+1):
          o=run(p,q,e,m,show=(p==10 and e==p)); bad=[x for x in o if x[2]>1.0001]
          if bad: print(m,p,q,'e',e,bad[:8],flush=True)
        print('done',p,q,flush=True)
