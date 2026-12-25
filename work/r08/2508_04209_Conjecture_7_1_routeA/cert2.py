import numpy as np, sys,time
rng=np.random.default_rng(int(sys.argv[1]))
def val(X,m,r):
    X=X-X.mean(0);Q,_=np.linalg.qr(X);n=len(X);P0=Q[:,:m]@Q[:,:m].T;P1=Q[:,m:]@Q[:,m:].T
    th=np.diag(P0);ph=np.diag(P1);d=ph+th/2
    A=d[:,None]+d[None]-2*P1-P0;M=A-1;D=ph[:,None]-ph[None]
    Z=np.maximum(M-P0,0)+.5*(1-abs(M))*abs(D)-.5*D*(d[:,None]-d[None])
    np.fill_diagonal(Z,0)
    return Z.sum()/2-(m+r)*(r+1)/2
W={};T0=time.time()
while time.time()-T0<150:
    n=rng.integers(3,13);k=rng.integers(1,n);r=rng.integers(0,min(k,5)+1);m=k-r
    X=rng.normal(size=(n,k))*np.exp(rng.normal(size=(n,1))*rng.choice([0,1,2]));b=val(X,m,r);s=.3
    for it in range(1000):
        Y=X+s*rng.normal(size=X.shape)*(rng.random((n,1))<.5);c=val(Y,m,r)
        if c>=b:X,b=Y,c
        else:s=max(s*.98,1e-4)
    if b>W.get((m,r),-9):W[m,r]=b
print({(int(a),int(b)):round(float(v),4) for (a,b),v in sorted(W.items())},flush=True)
