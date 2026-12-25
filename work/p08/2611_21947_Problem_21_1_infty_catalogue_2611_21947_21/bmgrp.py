import numpy as np,sys,time
def polar(A):
    u,_,v=np.linalg.svd(A); return u@v
def proj(T,U,V,W,m):
    B,r=T.shape[0],T.shape[1]; b=W.shape[1]
    F=np.fft.rfft(T,axis=3).transpose(0,3,1,2)
    G=polar(F[:,1:])
    Z=np.zeros((B,r+b,r+b)); Z[:,:r,:r]=F[:,0].real; s=np.sqrt(m)
    Z[:,:r,r:]=s*U; Z[:,r:,:r]=s*V; Z[:,r:,r:]=W
    Z=polar(Z)
    F=np.concatenate([Z[:,None,:r,:r].astype(complex),G],1)
    if m%2==0: F[:,-1]=polar(F[:,-1].real)
    return np.fft.irfft(F.transpose(0,2,3,1),m,axis=3),Z[:,:r,r:]/s,Z[:,r:,:r]/s,Z[:,r:,r:]
def mx(X): return np.max([np.abs(x).reshape(len(x),-1).max(1) if x[0].size else np.zeros(len(x)) for x in X],0)
def run(m,r,b,B,it,rng,keep=.1,it2=3000):
    n=m*r+b
    X=[rng.choice([-1.,1.],s)/np.sqrt(n) for s in ((B,r,r,m),(B,r,b),(B,b,r),(B,b,b))]
    X=list(proj(*X,m)); best=mx(X)*np.sqrt(n); bX=[x.copy() for x in X]
    for stage in (it,it2):
        for k in range(stage):
            t=(1+(best-1)*(0.9 if k%400<200 else .97))/np.sqrt(n); w=1.6 if k%3 else 1.0
            Y=[]
            for x in X:
                tt=t.reshape((-1,)+(1,)*(x.ndim-1)); Y.append(x+w*(np.clip(x,-tt,tt)-x))
            X=list(proj(*Y,m)); c=mx(X)*np.sqrt(n); i=c<best-1e-10
            best[i]=c[i]
            for y,x in zip(bX,X): y[i]=x[i]
        o=np.argsort(best)[:max(4,int(B*keep))]; best=best[o]; bX=[x[o] for x in bX]; X=[x.copy() for x in bX]
    return best,bX
def dense(X,j,m):
    T,U,V,W=[x[j] for x in X]; r=T.shape[0]; b=W.shape[0]; n=m*r+b; A=np.zeros((n,n))
    for p in range(r):
        for q in range(r):
            for i in range(m): A[p*m+i,q*m:(q+1)*m]=T[p,q,(i-np.arange(m))%m]
        for q in range(b): A[p*m:(p+1)*m,r*m+q]=U[p,q]; A[r*m+q,p*m:(p+1)*m]=V[q,p]
    A[r*m:,r*m:]=W; return A
if __name__=="__main__":
    T0=float(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2]))
    for n in map(int,sys.argv[3:]):
        res={}; Xs={}; t0=time.time()
        conf=[(m,(n-b)//m,b) for b in (0,1,2,3) for m in range(3,n+1) if (n-b)%m==0 and (n-b)//m+b<=8 and (n-b)//m<=7]
        while time.time()-t0<T0:
            m,r,b=conf[rng.integers(len(conf))]
            be,X=run(m,r,b,200,150,rng,.05,1200)
            if be[0]<res.get((m,r,b),9):
                res[m,r,b]=be[0]
                if be[0]<=min(res.values()): np.save(f"best_{n}.npy",dense(X,0,m)*np.sqrt(n))
        print(n,sorted((round(float(v),4),k) for k,v in res.items())[:5],flush=True)
