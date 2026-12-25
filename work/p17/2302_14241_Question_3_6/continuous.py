"""Continuous time, rate 1 (Theorem A'). Path v1..v_n,h with conductances b^j (b=n) and loop W at h; all n+1 vertices to be covered."""
import numpy as np
from scipy.linalg import expm
def law(c,t):
    n=len(c); c=np.array(c,float); d=c.sum(1); P=c/d[:,None]
    st=[(x,m) for m in range(1<<n) for x in range(n) if m>>x&1]; ix={s:i for i,s in enumerate(st)}
    Q=np.zeros((len(st),)*2)
    for (x,m),i in ix.items():
        Q[i,i]-=1
        for y in range(n): Q[i,ix[y,m|1<<y]]+=P[x,y]
    v=np.zeros(len(st))
    for x in range(n): v[ix[x,1<<x]]=d[x]/d.sum()
    v=v@expm(Q*t); out=np.zeros(1<<n)
    for (x,m),i in ix.items(): out[m]+=v[i]
    return out
def test(n,b,W,ts):
    c=[[0]*(n+1) for _ in range(n+1)]
    for j in range(n): c[j][j+1]=c[j+1][j]=b**j
    c[n][n]=W
    full=(1<<(n+1))-1; u=np.zeros(full+1); u[0]=1
    for t in ts:
        l=law(c,t); new=np.zeros(full+1)
        for a in range(full+1):
            if u[a]:
                for e in range(full+1): new[a|e]+=u[a]*l[e]
        u=new
    return u[full], law(c,sum(ts))[full]
if __name__=="__main__":
    for ts in [(1,1),(3,1),(.5,.5,.5),(9,1)]:
        for n in range(2,6):
            for W in (1e4,1e6,1e8):
                a,b=test(n,n,W,ts); print(ts,"n",n,"W",W,a,b,"fails" if a<b*(1-1e-6) else "")
