# x candidates and alpha
import numpy as np, sys,time
rng=np.random.default_rng(int(sys.argv[1]))
fx={'phi':lambda f,t:f,'f/(1-t)':lambda f,t:f/(1-t+1e-12),'f/(1-t/2)':lambda f,t:f/(1-t/2),'f+t/2':lambda f,t:f+t/2,'f+t':lambda f,t:f+t,'f(1-t)':lambda f,t:f*(1-t),'f/(f+1-t)..':lambda f,t:f/(1-t+1e-12)*.5+f*.5,'f(1-t/2)':lambda f,t:f*(1-t/2),'f(f+t)':lambda f,t:f*(f+t),'f2/(1-t)':lambda f,t:f*f/(1-t+1e-12)}
def val(X,m,r,al,g):
    X=X-X.mean(0);Q,_=np.linalg.qr(X);n=len(X);P0=Q[:,:m]@Q[:,:m].T;P1=Q[:,m:]@Q[:,m:].T
    th=np.diag(P0);ph=np.diag(P1);d=ph+al*th/2;x=g(ph,th);p=ph+th
    M=d[:,None]+d[None]-2*P1-al*P0-1;D=x[:,None]-x[None]
    Mp=p[:,None]+p[None]-2*P1-2*P0-1-(th[:,None]+th[None])/2
    Z=np.maximum(Mp,0)+.5*(1-abs(M))*abs(D)-.5*D*(d[:,None]-d[None])
    np.fill_diagonal(Z,0)
    return Z.sum()/2-(m+r)*(r+1)/2
for al in [0,1,2]:
  for nm,g in fx.items():
    W={}
    for (m,r) in [(1,1),(2,1),(1,2),(3,3),(5,1)]:
      W[m,r]=-9
      for rep in range(5):
        n=rng.integers(m+r+1,m+r+6)
        X=rng.normal(size=(n,m+r))*np.exp(rng.normal(size=(n,1))*rng.choice([0,1,2]));b=val(X,m,r,al,g);s=.3
        for it in range(1000):
            Y=X+s*rng.normal(size=X.shape)*(rng.random((n,1))<.5);c=val(Y,m,r,al,g)
            if c>=b:X,b=Y,c
            else:s=max(s*.98,1e-4)
        W[m,r]=max(W[m,r],b)
    print(al,nm,[round(float(v),3) for v in W.values()],flush=True)
