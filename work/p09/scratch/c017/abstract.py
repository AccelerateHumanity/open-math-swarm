# (A) J doubly stochastic, u centred: (|Ju|_p/|u|_p)^q <= c^2 ?  c = norm of J on centred vectors, q = p/(p-1)
# (B) A,B doubly stochastic, AA^T+BB^T <= I on centred vectors, s=Au=Bv centred: (|s|/|u|)^q+(|s|/|v|)^q <= 1 ?
import numpy as np, itertools, sys
NS=(3,4)
from scipy.optimize import minimize
rng=np.random.default_rng(1)
def setup(n):
    return np.array([np.eye(n)[list(s)] for s in itertools.permutations(range(n))])
def ds(x,P):
    w=x*x; return np.tensordot(w/(w.sum()+1e-300),P,1)
N=lambda v,p:(np.abs(v)**p).sum()**(1/p)
def fA(x,n,p,P):
    J=ds(x[n:],P);u=x[:n]-x[:n].mean();q=p/(p-1);c=np.linalg.norm(J-1/n,2)
    if N(u,p)<1e-9 or c<1e-4 or c>1-1e-5: return 5.
    return q*np.log(N(J@u,p)/N(u,p)+1e-300)/(2*np.log(c))     # want >= 1
def fB(x,n,p,P):
    m=len(P);A=ds(x[n:n+m],P)-1/n;K=ds(x[n+m:],P)-1/n;q=p/(p-1);s=x[:n]-x[:n].mean()
    if N(s,p)<1e-9: return 5.
    Q=np.eye(n)-A@A.T; w,U=np.linalg.eigh(Q)
    if w[0]<1e-8: return 5.
    R=U@np.diag(w**-.5)@U.T
    t=1/np.linalg.norm(R@K,2)
    B=min(t,1.)*K
    u=np.linalg.lstsq(A,s,rcond=1e-10)[0];v=np.linalg.lstsq(B,s,rcond=1e-10)[0]
    if abs(A@u-s).max()+abs(B@v-s).max()>1e-7*abs(s).max(): return 5.
    return -np.logaddexp(q*np.log(N(s,p)/N(u,p)),q*np.log(N(s,p)/N(v,p)))
for name,f,k in (('A',fA,1),('B',fB,2)):
    for n in NS:
        P=setup(n)
        for p in (1.05,1.3,1.6,1.9):
            b=(9,None)
            for t in range(16 if n==3 else 5):
                x=rng.normal(size=n+k*len(P))**(1 if t%2 else 3)
                for _ in range(2):
                    r=minimize(f,x,args=(n,p,P),method='Powell',options=dict(maxiter=8)); x=r.x
                if r.fun<b[0]: b=(r.fun,x)
            x=b[1];m=len(P)
            print(name,n,p,'min',b[0],np.round(ds(x[n:n+m],P),3).tolist(),np.round(ds(x[n+m:],P),3).tolist() if k>1 else '',np.round(x[:n]-x[:n].mean(),3),flush=True)
