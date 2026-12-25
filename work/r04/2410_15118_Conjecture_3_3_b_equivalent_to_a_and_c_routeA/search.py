# minimise  R(B) = log(||B:l2->lp|| / ||B||_{S_r}) / (1/p-1/2)   over n x d matrices B (normalised so that p->2 stays O(1))
# inner max: monotone power iteration from many starts; outer: subgradient bundle on active local maxima
import numpy as np, sys
from scipy.optimize import linprog
def inner(B,X,p,it):
    # X: d x K unit columns
    for _ in range(it):
        Y=B@X; a=np.abs(Y)
        G=np.where(a>1e-300,a**(p-2),0)*Y
        X=B.conj().T@G; X/=np.linalg.norm(X,axis=0)+1e-300
    Y=B@X
    return X,(np.abs(Y)**p).sum(0)**(1/p)
def val(B,X,p,it=60):
    X,v=inner(B,X,p,it); r=2*p/(2-p); c=1/p-.5
    U,s,V=np.linalg.svd(B,full_matrices=False)
    ns=s.max()*((s/s.max())**r).sum()**(1/r)
    f=np.log(v/ns)/c
    gs=(U*((s/ns)**(r-1)/ns))@V   # grad log norm
    return X,f,gs
def rnd(rng,shape,cx):
    z=rng.standard_normal(shape)
    return z+1j*rng.standard_normal(shape) if cx else z
def run(n,d,p,cx,rng,B=None,K=200,steps=400,verbose=0):
    c=1/p-.5
    if B is None:
        B=rnd(rng,(n,d),cx)
        m=rng.integers(4)
        if m==1: B*=np.exp(rng.standard_normal((n,1)))
        if m==2: B*=rng.random((n,d))<.5; B=B+1e-3*rnd(rng,(n,d),cx)
        if m==3: B=np.linalg.qr(B)[0] if n>=d else B
    B=B/np.linalg.norm(B)
    X=rnd(rng,(d,K),cx);X/=np.linalg.norm(X,axis=0)
    X,f,gs=val(B,X,p,300); cur=f.max(); tr=.1
    for t in range(steps):
        idx=[];srt=np.argsort(-f)
        for i in srt:
            if f[i]<cur-4*tr-1e-9 or len(idx)>=40: break
            if all(abs(np.vdot(X[:,i],X[:,j]))<1-1e-7 for j in idx): idx.append(i)
        Gs=[]
        for i in idx:
            x=X[:,i];y=B@x;a=np.abs(y);N=(a**p).sum()
            g=(np.where(a>1e-300,a**(p-2),0)*y/N)[:,None]*x.conj()[None,:]
            g=(g-gs)/c
            Gs.append(np.concatenate([g.real.ravel(),g.imag.ravel()]) if cx else g.ravel())
        Gs=np.array(Gs); e=cur-f[idx]
        # min-norm-type step: min_l |sum l G|^2 * tr/2 + l.e  over simplex (Frank-Wolfe/away -> small FISTA)
        l=np.ones(len(idx))/len(idx);Q=Gs@Gs.T*tr;L=np.linalg.norm(Q,2)+1e-12;z=l.copy();th=1
        for _ in range(300):
            w=z-(Q@z+e)/L;u=np.sort(w)[::-1];cs=(np.cumsum(u)-1)/np.arange(1,len(u)+1)
            k=np.nonzero(u>cs)[0][-1];ln=np.maximum(w-cs[k],0)
            t2=(1+np.sqrt(1+4*th*th))/2;z=ln+(th-1)/t2*(ln-l);l=ln;th=t2
        s=-(l@Gs)*tr
        S=(s[:n*d]+1j*s[n*d:]).reshape(n,d) if cx else s.reshape(n,d)
        B2=B+S;B2/=np.linalg.norm(B2)
        X2=X.copy();k=K//4;X2[:,-k:]=rnd(rng,(d,k),cx);X2/=np.linalg.norm(X2,axis=0)
        X2,f2,g2=val(B2,X2,p,40)
        if f2.max()<cur-1e-12: B,X,f,gs=B2,X2,f2,g2;cur=f.max();tr=min(tr*1.5,1)
        else:
            o=np.argsort(-f2)[:10]; X[:,-10:]=X2[:,o]; X,f,gs=val(B,X,p,40);cur=max(f.max(),-9); tr*=.5
            if tr<1e-9: break
    X=rnd(rng,(d,4000),cx);X/=np.linalg.norm(X,axis=0);X,f,_=val(B,X,p,1500)
    return f.max(),B
if __name__=="__main__":
    seed,T=int(sys.argv[1]),float(sys.argv[2]);import time;t0=time.time();rng=np.random.default_rng(seed);best={}
    np.set_printoptions(precision=4,suppress=True,linewidth=160)
    while time.time()-t0<T:
        d=int(rng.integers(2,7));n=d+int(rng.integers(0,6));p=float(rng.choice([1.1,4/3,1.6,1.9,1.99]));cx=bool(rng.random()<.25)
        v,B=run(n,d,p,cx,rng)
        k=(p,cx); 
        if v<best.get(k,(9,))[0]: best[k]=(v,n,d)
        if v<-1e-6:
            print("NEG",v,n,d,p,cx,seed,flush=True);np.save(f"/root/lab/tmp/neg_{seed}_{time.time():.0f}.npy",B);print(B)
    for k in sorted(best): print(k,best[k])
