# signed weights: w_ij = x_ij * relu(-<u_i,u_j>-t); positive value = signed violation
import sys,time,numpy as np
from scipy.optimize import minimize
def f(z,n,d,iu,p,t):
    U=z[:n*d].reshape(n,d); X=z[n*d:]
    nr=np.linalg.norm(U,axis=1,keepdims=True); V=U/nr
    s=-(V@V.T)[iu]-t; act=s>0; s=np.where(act,s,0); w=X*s
    if abs(w).max()<1e-12: return 10.,np.zeros_like(z)
    W=np.zeros((n,n)); W[iu]=w; W=W+W.T
    l,Q=np.linalg.eigh(W); a=np.maximum(l,0); b=np.maximum(-l,0)
    Ep=(a**p).sum(); Em=(b**p).sum()
    val=np.log(Ep/Em)/(p-1)+np.log(t)
    D=(Q*(p/(p-1)*(a**(p-1)/Ep+b**(p-1)/Em)))@Q.T; dw=2*D[iu]
    H=np.zeros((n,n)); H[iu]=-dw*X*act; H=H+H.T
    dV=H@V; dU=(dV-(dV*V).sum(1,keepdims=True)*V)/nr
    return -val,-np.concatenate([dU.ravel(),dw*s])
if __name__=="__main__":
    seed=int(sys.argv[1]);T=float(sys.argv[2]);R=np.random.default_rng(seed);t0=time.time();best={}
    while time.time()-t0<T:
        n=int(R.integers(4,13));d=int(R.integers(1,7));p=float(R.choice([2,2.5,3.5,4.5,6.5,10.5]));t=float(R.choice([.1,.2,.25,1/3,.4,.5,.6,.7,.8]))
        iu=np.triu_indices(n,1);z=R.normal(size=n*d+len(iu[0]))
        r=minimize(f,z,args=(n,d,iu,p,t),jac=True,method='L-BFGS-B',options=dict(maxiter=800))
        k=(round(t,3),p)
        if -r.fun>best.get(k,(-9,))[0]+1e-6:
            best[k]=(-r.fun,n,d)
            if -r.fun>1e-5: np.save(f"sgn_{k[0]}_{p}.npy",np.concatenate([[n,d,t,p],r.x]))
    for k in sorted(best): print(k,round(best[k][0],6),best[k][1:])
