# lp7 plus Hibi (h_n+..+h_{n-i}<=h_1+..+h_{i+1}) and Stanley (h_0+..+h_i<=h_s+..+h_{s-i}, s=deg h*) inequalities; loop over s; H0 also nonneg etc.
import sys, numpy as np
from scipy.optimize import linprog
from lp6 import mul,pw
def run(p,q,e,m,s0,show=False):
    n=p+q-1;N=n+1
    J=[1]*m;S=[(-1)**j for j in range(m)]
    A=pw(J,p+q); B=mul(pw(J,p),pw(S,q)); P1=pw([1,1],e); Pd=pw([1,1],p-q)
    rows=[]
    for k in range(n+e+1):
        r=[P1[k-j] if 0<=k-j<=e else 0 for j in range(N)]
        rows.append([-x for x in r]+r); rows.append([-x for x in r]+[-x for x in r])
    for k in range(n+p-q+1):
        rows.append([0]*N+[-(Pd[k-j]) if 0<=k-j<=p-q else 0 for j in range(N)])
    z=[0]*(2*N); z[1]=-1; z[N+1]=1; z[0]=2*(e-q); rows.append(z)
    z=[0]*(2*N); z[1]=-1; z[N+1]=-1; rows.append(z)
    z=[0]*(2*N); z[0]=1; z[N]=-1; rows.append(z)
    for i in range(0,n//2+1):
        z=[0]*(2*N)
        for j in range(i+1): z[n-j]+=1; z[j+1]-=1
        rows.append(z)
        z=[0]*(2*N)
        for j in range(min(i,s0)+1): z[j]+=1; z[s0-j]-=1
        rows.append(z)
    out=[]
    rows=[r for r in rows if any(r)]
    for i in range(1,n+1):
        sc=[float(A[m*i-j]) if 0<=m*i-j<len(A) else 0 for j in range(N)]
        s=[1/(x if x>0 else 1.0) for x in sc]
        G=np.array([[float(x)*s[j%N] for j,x in enumerate(r)] for r in rows]); G/=np.abs(G).max(axis=1,keepdims=True)
        Aeq=np.array([[ (1.0 if sc[j]>0 and j<=s0 else 0.0) for j in range(N)]+[0]*N])
        for sg in (1,-1):
            c=[0]*N+[-sg*float(B[m*i-j])*s[j] if 0<=m*i-j<len(B) else 0 for j in range(N)]
            r=linprog(c,A_ub=G,b_ub=np.zeros(len(G)),A_eq=Aeq,b_eq=[1],bounds=[(0,None if j<=s0 else 0) for j in range(N)]+[(None,None)]*N,method='highs')
            v=round(-r.fun,4) if r.status==0 else -r.status
            out.append((i,sg,v))
            if show and v>1.0001: 
                x=r.x*np.array(s*2); x/=x[0] if x[0]>1e-14 else 1
                print('  s',s0,'i',i,sg,v,'h',['%.3g'%y for y in x[:N]],'g',['%.3g'%y for y in x[N:]])
    return out
if __name__=='__main__':
    m=int(sys.argv[1])
    for q in (1,2):
      for p in map(int,sys.argv[2].split(',')):
        for e in (p,):
          for s0 in range(2,p+q):
            o=run(p,q,e,m,s0,show=(p==14 and s0 in(8,12))); bad=[x for x in o if x[2]>1.0001]
            if bad: print(m,p,q,'e',e,'s',s0,bad[:8],flush=True)
        print('done',p,q,flush=True)
