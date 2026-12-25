import numpy as np, sys,time
rng=np.random.default_rng(int(sys.argv[1]))
def val(X,m,r):
    X=X-X.mean(0);Q,_=np.linalg.qr(X);n=len(X);P=Q@Q.T;P0=Q[:,:m]@Q[:,:m].T;P1=P-P0
    th=np.diag(P0);ph=np.diag(P1);p=th+ph
    tb=(th[:,None]+th[None])/2;a1=ph[:,None]+ph[None]-2*P1
    M=a1+tb-2*P0-1;of=1-np.eye(n)
    tgt=(m+r)*(r+1)/2;s=1-tb
    T=(np.maximum(M,0)*of).sum()/2-tgt
    w=1/(1-th);av=(w[:,None]+w[None])/2
    F=((a1-2*P0)**2*av*of).sum()/8
    R=((s-abs(M))**2/s*of).sum()/8
    D=(ph[:,None]-ph[None])**2
    B1=F-R-tgt
    B2=(w*(ph*(r+1)-P@ph)+th).sum()-2*tgt
    B3=(D*av).sum()/8-R
    # s=1 variants / s=1-min
    s2=1-np.minimum(th[:,None],th[None]);F2=((M+s2)**2/s2*of).sum()/8
    return dict(T=T,B1=B1,B2=B2,B3=B3)
for key in ['T','B1','B2','B3']:
    W={};T0=time.time()
    while time.time()-T0<40:
        n=rng.integers(3,11);k=rng.integers(1,n);r=rng.integers(0,min(k,4)+1);m=k-r
        X=rng.normal(size=(n,k))*np.exp(rng.normal(size=(n,1))*rng.choice([0,1,2]));b=val(X,m,r)[key];s=.3
        for it in range(800):
            Y=X+s*rng.normal(size=X.shape)*(rng.random((n,1))<.5);c=val(Y,m,r)[key]
            if c>=b:X,b=Y,c
            else:s=max(s*.98,1e-4)
        if b>W.get((m,r),-9):W[m,r]=b
    print(key,{(int(a),int(b)):round(float(v),4) for (a,b),v in sorted(W.items())},flush=True)
