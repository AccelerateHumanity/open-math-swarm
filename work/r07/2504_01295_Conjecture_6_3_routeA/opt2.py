# same with t fixed
import sys,time,numpy as np
from opt import f
from scipy.optimize import minimize
seed=int(sys.argv[1]);T=float(sys.argv[2]);R=np.random.default_rng(seed);t0=time.time();best={}
def g(z,n,d,iu,p,s,tl):
    v,gr=f(np.append(z,tl),n,d,iu,p,s); return v,gr[:-1]
while time.time()-t0<T:
    n=int(R.integers(5,21));d=int(R.integers(2,8));p=float(R.choice([2,2.3,3,4,8]));sg=int(R.choice([1,1,-1]));t=float(R.choice([.22,.3,.4,.45,.6,.7,.8,.9]))
    iu=np.triu_indices(n,1);z=np.concatenate([R.normal(size=n*d),R.normal(size=len(iu[0]))])
    r=minimize(g,z,args=(n,d,iu,p,sg,np.log(t/(1-t))),jac=True,method='L-BFGS-B',options=dict(maxiter=1500))
    k=(sg,t,p)
    if -r.fun>best.get(k,(-9,))[0]:
        best[k]=(-r.fun,n,d)
        if -r.fun>1e-7: print("POS",k,best[k],flush=True); np.save(f"pos2_{seed}_{k}.npy",r.x)
for k in sorted(best): print(k,round(best[k][0],6),best[k][1:])
