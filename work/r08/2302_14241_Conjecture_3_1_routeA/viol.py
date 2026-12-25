# (A) smallest pi_y with D_y<0 ; (B) largest (sum of losses)/(sum of gains). D computed stably (no cancellation for small pi).
import numpy as np, sys, time
from scipy.optimize import minimize
def Dall(x,n,iu,t,s):
    W=np.zeros((n,n)); W[iu]=np.exp(np.clip(x,-30,30)); W=W+W.T-np.diag(np.diag(W))
    d=W.sum(1); P=W/d[:,None]; pi=d/d.sum(); T=t+s
    B=np.repeat(P[None],n,0); i=np.arange(n); B[i,i,:]=0; B[i,:,i]=0
    h=np.ones((n,n)); h[i,i]=0
    S=[h@pi]; F=[pi.copy()]
    for k in range(1,T+1):
        F.append(pi*np.einsum('yv,yv->y',P,h))   # pi_y P_y(X_1..X_k != y)
        h=np.einsum('yuv,yv->yu',B,h); S.append(h@pi)
    F=np.array(F);S=np.array(S)
    G1=F[:t+1].sum(0);G2=F[:s+1].sum(0)
    D1=F[:s+1].sum(0)-F[t+1:T+1].sum(0)-G1*G2
    D2=S[T]-S[t]*S[s]
    return np.where(G1*G2<.3,D1,D2),pi,S,W
def fA(x,n,iu,t,s):
    D,pi,S,W=Dall(x,n,iu,t,s); return D[0]/(S[t][0]*S[s][0]+1e-300)
def fB(x,n,iu,t,s):
    D,pi,S,W=Dall(x,n,iu,t,s); return D[D<0].sum()/D[D>0].sum() if (D<0).any() else (D/(S[t]*S[s]*pi+1e-300)).min()
def fC(x,n,iu,t,s,p0):
    D,pi,S,W=Dall(x,n,iu,t,s); return D[0]/(S[t][0]*S[s][0]+1e-300)+20*max(0,pi[0]-p0)
if __name__=="__main__":
    mode=sys.argv[1]; r=np.random.default_rng(int(sys.argv[2])); T0=float(sys.argv[3]); t0=time.time(); best={}
    while time.time()-t0<T0:
        n=int(r.integers(3,7)); iu=np.triu_indices(n); m=len(iu[0])
        t=int(r.choice([1,1,1,3,3,5,9])); s=int(r.choice([2,2,2,4,4,6,10,30]))
        x=r.normal(size=m)*r.choice([.5,2,4]); x[r.random(m)<r.choice([0,.3,.6])]=-25
        if mode=='B': a=(n,iu,t,s); f=fB; key=(t,s)
        else: p0=float(r.choice([.2,.25,.3,.35,.4,.45])); a=(n,iu,t,s,p0); f=fC; key=(p0,t,s)
        q=minimize(f,x,args=a,method='L-BFGS-B',options=dict(maxiter=200))
        if q.fun<best.get(key,(9,))[0]: best[key]=(q.fun,q.x,n)
    for k in sorted(best):
        fv,x,n=best[k]; D,pi,S,W=Dall(x,n,np.triu_indices(n),*k[-2:])
        print(k,n,'val %.5g'%fv,'pi',np.round(pi,4),'D',np.array2string(D,precision=2))
