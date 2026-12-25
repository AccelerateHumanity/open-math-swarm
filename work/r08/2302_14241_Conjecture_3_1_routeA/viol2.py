# mode P: minimal pi_y among violators; mode R: max loss/gain; mode F: min D/(pi S S) at given pi cap
import numpy as np, sys, time
from scipy.optimize import minimize
from viol import Dall
def norm(x,a): D,pi,S,W=Dall(x,*a); return D,pi,S
def stage(x,a): # find violation: minimise D0/(S S)
    D,pi,S=norm(x,a); T=a[2],a[3]
    return D[0]/(S[T[0]][0]*S[T[1]][0]+1e-300)
def R(x,a):
    D,pi,S=norm(x,a); return D[0]/D[1:][D[1:]>0].sum() if D[0]<0 else 0
def Pm(x,a):
    D,pi,S=norm(x,a); q=D[0]/(S[a[2]][0]*S[a[3]][0]+1e-300)
    return pi[0]+ (1e3*(q+1e-4) if q>-1e-4 else 0)
mode=sys.argv[1]; r=np.random.default_rng(int(sys.argv[2])); T0=float(sys.argv[3]); t0=time.time(); best={}; cnt={}
while time.time()-t0<T0:
    n=int(r.integers(4,7)); iu=np.triu_indices(n); m=len(iu[0])
    t=int(r.choice([1,1,3,5,9])); s=int(r.choice([2,2,4,6,10,30])); a=(n,iu,t,s)
    ok=False
    for _ in range(3000):
        x=r.normal(size=m)*r.choice([1,2,4]); x[r.random(m)<r.choice([.3,.6])]=-25; x[iu[0]==0]+=r.choice([0,3,6]); x[0]=-25 if r.random()<.7 else x[0]
        if stage(x,a)<-1e-3: ok=True;break
    k=(t,s); cnt.setdefault(k,[0,0]); cnt[k][0]+=ok; cnt[k][1]+=1
    if not ok: continue
    f=R if mode=='R' else Pm
    for _ in range(2):
        q=minimize(f,x,args=(a,),method='Nelder-Mead',options=dict(maxiter=2500,maxfev=2500,adaptive=True)); x=q.x
    if q.fun<best.get(k,(9,))[0]: best[k]=(q.fun,x,n)
print(cnt)
for k in sorted(best):
    fv,x,n=best[k]; D,pi,S,W=Dall(x,n,np.triu_indices(n),*k); print(k,n,'val %.5g'%fv,'pi',np.round(pi,4),'D',np.array2string(D,precision=3)); print(np.array2string(W/W.max(),precision=3,suppress_small=True))
