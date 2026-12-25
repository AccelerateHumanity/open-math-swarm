import numpy as np, sys, time
rng=np.random.default_rng(int(sys.argv[1]))
from tight import build
def val(X,s,tau,fx):
    X=X-X.mean(0);Qq,_=np.linalg.qr(X);n=len(X);Q=Qq[:,:s]@Qq[:,:s].T;R=Qq[:,s:]@Qq[:,s:].T
    th=np.diag(Q);rh=np.diag(R);pi=rh+th/2;of=1-np.eye(n)
    S=lambda u:u[:,None]+u[None]
    al=S(pi)-2*(Q+R);at=S(rh)-2*R+tau/2*(S(th)-2*Q)
    x=fx(rh,th);dx=x[:,None]-x[None];pt=rh+tau/2*th;dt=pt[:,None]-pt[None];dp=pi[:,None]-pi[None]
    ne=al**2-2*at*abs(dx);ed=(2-al)**2-2*(2-at)*abs(dx)
    return ((np.minimum(ne,ed)-dp**2-np.outer(th,th)+2*dx*dt)*of).sum()
F={'r/(1-th)':lambda r,t:r/(1-t+1e-12),'r/(r+1-r-t..)sq':lambda r,t:r*(1+t),'r(1-t)':lambda r,t:r*(1-t),'r/(r+t)*':lambda r,t:r*(r/(r+t+1e-12)),
 'p>=':lambda r,t:np.clip(r-t,0,1),'r+tr/(1-t)/2':lambda r,t:r*(1+t/2/(1-t+1e-12))}
if __name__=="__main__":
  for nm,fx in F.items():
   for tau in (0,1,2):
    W=(9,);T0=time.time()
    st=[build(*a)[:2] for a in [([2,3],'d'),([1,3],'dd'),([1,3],'did')]]
    while time.time()-T0<float(sys.argv[2]):
        if rng.random()<.4:
            X,s=st[rng.integers(3)];X=X+rng.normal(size=X.shape)*.05;n,k=X.shape;t=k-s
        else:
            n=rng.integers(3,9);k=rng.integers(1,n);t=rng.integers(0,k+1);s=k-t
            X=rng.normal(size=(n,k))*np.exp(rng.normal(size=(n,1))*rng.choice([0,1,2]))
        b=val(X,s,tau,fx);h=.3
        for it in range(500):
            Y=X+h*rng.normal(size=X.shape)*(rng.random((n,1))<.5);c=val(Y,s,tau,fx)
            if c<=b:X,b=Y,c
            else:h=max(h*.98,1e-4)
        if b<W[0]:W=(round(float(b),5),int(n),int(s),int(t))
    print(nm,tau,W,flush=True)
