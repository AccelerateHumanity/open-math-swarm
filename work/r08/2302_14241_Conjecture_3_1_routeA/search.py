# minimise Q = sum_y D_y / sum_y pi_y/(1-pi_y) S_y(t)S_y(s) over symmetric edge weights (negative Q = counterexample)
import numpy as np, sys, time
from scipy.optimize import minimize
def Q(x,n,iu,t,s,full=False,L=30):
    W=np.zeros((n,n)); e=np.exp(np.clip(x,-L,L)); W[iu]=e; W=W+W.T-np.diag(np.diag(W))
    d=W.sum(1); pi=d/d.sum(); A=W/np.sqrt(np.outer(d,d)); num=den=0; D=[]
    B=np.repeat(A[None],n,0); i=np.arange(n); B[i,i,:]=0; B[i,:,i]=0
    v=np.repeat(np.sqrt(pi)[None],n,0); v[i,i]=0
    lam,U=np.linalg.eigh(B); c=np.einsum('yiv,yi->yv',U,v)**2
    # scale by global top eigenvalue to avoid underflow
    m=np.abs(lam).max(); l=lam/m
    f=lambda k:(c*l**k).sum(1)
    P=f(t)*f(s); D=f(t+s)-P; den=(pi/(1-pi)*P).sum()
    return (D,pi,W,lam) if full else D.sum()/max(den,1e-280)
if __name__=="__main__":
    seed=int(sys.argv[1]); T=float(sys.argv[2]); r=np.random.default_rng(seed); t0=time.time(); best={}
    while time.time()-t0<T:
        n=int(r.integers(3,8)); iu=np.triu_indices(n); m=len(iu[0])
        t=int(r.choice([1,1,1,3,3,5,9,21])); s=int(r.choice([2,2,2,4,4,6,10,20,60,200]))
        sc=r.choice([.5,2,5,10]); x=r.normal(size=m)*sc
        x[r.random(m)<r.choice([0,.3,.6])]=-25
        if r.random()<.5: x[iu[0]==iu[1]]=-25
        q=minimize(Q,x,args=(n,iu,t,s),method='L-BFGS-B',options=dict(maxiter=150))
        k=(n,t,s)
        if q.fun<best.get(k,(9,))[0]: best[k]=(q.fun,q.x)
    for k in sorted(best,key=lambda k:best[k][0])[:25]:
        D,pi,W,lam=Q(best[k][1],k[0],np.triu_indices(k[0]),k[1],k[2],True)
        print(k,best[k][0],'pi',np.round(pi,3),'D',D)
