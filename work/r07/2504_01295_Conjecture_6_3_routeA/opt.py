# maximise log(E+/E-)/(p-1)+log t over W_ij = x_ij^2*relu(-<u_i,u_j>-t); positive value = counterexample
import numpy as np, sys
from scipy.optimize import minimize
def unpack(z,n,d,iu):
    U=z[:n*d].reshape(n,d); X=z[n*d:-1]; t=1/(1+np.exp(-z[-1])); return U,X,t
def f(z,n,d,iu,p,sgn):
    U,X,t=unpack(z,n,d,iu)
    nr=np.linalg.norm(U,axis=1,keepdims=True); V=U/nr
    G=V@V.T; g=G[iu]; s=-g-t; act=s>0; s=np.where(act,s,0)
    w=X*X*s
    if w.max()<1e-12: return 10.,np.zeros_like(z)
    W=np.zeros((n,n)); W[iu]=w; W=W+W.T
    l,Q=np.linalg.eigh(W)
    a=np.maximum(l,0); b=np.maximum(-l,0)
    Ep=(a**p).sum(); Em=(b**p).sum()
    val=sgn*(np.log(Ep)-np.log(Em))/(p-1)+np.log(t)
    dl=sgn*p/(p-1)*(a**(p-1)/Ep+b**(p-1)/Em)
    D=(Q*dl)@Q.T; dw=2*D[iu]
    dX=dw*2*X*s
    ds=dw*X*X*act
    H=np.zeros((n,n)); H[iu]=-ds; H=H+H.T
    dV=H@V; dU=(dV-(dV*V).sum(1,keepdims=True)*V)/nr
    dt=1/t-ds.sum()
    return -val,-np.concatenate([dU.ravel(),dX,[dt*t*(1-t)]])
if __name__=="__main__":
    seed=int(sys.argv[1]); T=float(sys.argv[2]); import time; t0=time.time()
    R=np.random.default_rng(seed); best={}; cnt=0
    while time.time()-t0<T:
        n=int(R.integers(5,17)); d=int(R.integers(2,7)); p=float(R.choice([2.05,2.3,2.6,3,3.5,4,6])); sg=int(R.choice([1,1,-1]))
        iu=np.triu_indices(n,1)
        z=np.concatenate([R.normal(size=n*d),R.normal(size=len(iu[0])),[R.normal()*1-1]])
        r=minimize(f,z,args=(n,d,iu,p,sg),jac=True,method='L-BFGS-B',options=dict(maxiter=1500))
        cnt+=1; k=(p,sg); U,X,t=unpack(r.x,n,d,iu)
        if -r.fun>best.get(k,(-9,))[0]:
            best[k]=(-r.fun,n,d,t)
            if -r.fun>1e-7: print("POS",k,best[k],flush=True); np.save(f"pos_{seed}_{p}_{sg}.npy",r.x)
    print(cnt); 
    for k in sorted(best): print(k,best[k])
