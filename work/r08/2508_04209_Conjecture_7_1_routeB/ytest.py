# Y(tau,xi,lam): sum_{i!=j} min over edge/nonedge of [W^2 - g^2 - 2 lam c_tau|dx| + 2 lam dx d(rho+tau th/2)] >=0 ?
# c_tau: nonedge a_tau, edge 2-a_tau, a_tau=a^R+tau/2 a^Q; W: nonedge al, edge 2-al; x=rho+xi*theta
import numpy as np, sys, time
rng=np.random.default_rng(int(sys.argv[1]))
def val(X,s,tau,xi,lam):
    X=X-X.mean(0);Qq,_=np.linalg.qr(X);n=len(X);Q=Qq[:,:s]@Qq[:,:s].T;R=Qq[:,s:]@Qq[:,s:].T
    th=np.diag(Q);rh=np.diag(R);pi=rh+th/2;of=1-np.eye(n)
    S=lambda u:u[:,None]+u[None]
    al=S(pi)-2*(Q+R);at=S(rh)-2*R+tau/2*(S(th)-2*Q)
    x=rh+xi*th;dx=x[:,None]-x[None];pt=rh+tau/2*th;dt=pt[:,None]-pt[None];dp=pi[:,None]-pi[None]
    ne=al**2-2*lam*at*abs(dx);ed=(2-al)**2-2*lam*(2-at)*abs(dx)
    return ((np.minimum(ne,ed)-dp**2-np.outer(th,th)+2*lam*dx*dt)*of).sum()
if __name__=="__main__":
  for (tau,xi,lam) in [(1,.5,1),(2,.5,1),(0,.5,1),(1,0,1),(0,0,1),(2,0,1),(2,1,1),(1,1,1),(1.5,.5,1),(.5,.5,1)]:
    W=(9,);T0=time.time()
    while time.time()-T0<float(sys.argv[2]):
        n=rng.integers(3,9);k=rng.integers(1,n);t=rng.integers(0,k+1);s=k-t
        X=rng.normal(size=(n,k))*np.exp(rng.normal(size=(n,1))*rng.choice([0,1,2]));b=val(X,s,tau,xi,lam);h=.3
        for it in range(500):
            Y=X+h*rng.normal(size=X.shape)*(rng.random((n,1))<.5);c=val(Y,s,tau,xi,lam)
            if c<=b:X,b=Y,c
            else:h=max(h*.98,1e-4)
        if b<W[0]:W=(b,int(n),int(s),int(t))
    print((tau,xi,lam),W,flush=True)
