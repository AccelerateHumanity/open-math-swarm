"""Weighted search. Unit vectors u_i, t>=1; edges = {<u_i,u_j> <= -1/t}, so chi_v <= 1+t.
Maximise log(E+/E-) - (p-1) log t (sign=+1) or log(E-/E+) - (p-1) log t (sign=-1) over W>=0 on edges.
Positive value = weighted counterexample."""
import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np, sys, time
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1])); T=float(sys.argv[2])
def fun(s,I,J,n,p,sign,lt):
    W=np.zeros((n,n)); W[I,J]=s*s; W+=W.T
    l,V=np.linalg.eigh(W); m=l[-1]
    if m<1e-9: return 0.,0*s
    a=np.maximum(l,0)/m; b=np.maximum(-l,0)/m
    Ep=(a**p).sum(); Em=(b**p).sum()
    G=(V*(p*a**(p-1)/Ep+p*b**(p-1)/Em)/m)@V.T
    f=sign*(np.log(Ep)-np.log(Em))-(p-1)*lt
    return -f, -sign*(2*G[I,J])*2*s
best={}
t0=time.time(); runs=0
while time.time()-t0<T:
    fam=rng.integers(3); 
    if fam==0:
        d=int(rng.integers(2,7)); n=int(rng.integers(5,26)); U=rng.normal(size=(n,d)); U/=np.linalg.norm(U,axis=1)[:,None]
    elif fam==1:
        d=2; n=int(rng.integers(5,31)); a=2*np.pi*np.arange(n)/n; U=np.c_[np.cos(a),np.sin(a)]
    else:
        d=int(rng.integers(3,6)); U=np.array([[1-2*((x>>i)&1) for i in range(d)] for x in range(2**d)])/np.sqrt(d)
        n=len(U)
    M=U@U.T; vals=np.unique(np.round(-M[M<-.05],9))
    if not len(vals): continue
    v=rng.choice(vals); t=1/v
    I,J=np.where(np.triu(M<=-v+1e-9,1)); t=1/min(-M[I,J])
    if len(I)<3 or t<1.0001: continue
    for p in (2.0,2.2,2.5,3.0,4.0):
      for sign in (1,-1):
        r=minimize(fun,rng.random(len(I))+.05,args=(I,J,n,p,sign,np.log(t)),jac=True,method="L-BFGS-B",options=dict(maxiter=300))
        runs+=1; k=(p,sign,int(fam))
        if k not in best or -r.fun>best[k][0]: best[k]=(-r.fun,n,d,t)
        if -r.fun>1e-5:
            print("HIT",k,-r.fun,n,d,t,flush=True); np.savez("/root/lab/tmp/hit_%s_%d_%d.npz"%(sys.argv[1],p*10,sign),U=U,I=I,J=J,s=r.x,t=t,p=p,sign=sign)
print(runs)
for k in sorted(best): print(k,best[k])
