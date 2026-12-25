"""Numerical checks for the exchange proof of d((A+A)/2) <= d(A)/2 in the plane.
1) random/annealed search for min|a+b-2x| / d(A) > 1 (none expected);
2) runs the descent of the proof itself and checks every step."""
import numpy as np, itertools, sys, time
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
T=float(sys.argv[2]) if len(sys.argv)>2 else 60
def cross(a,b): return a[...,0]*b[...,1]-a[...,1]*b[...,0]
def hull(P):
    p=sorted(map(tuple,P)); 
    def half(p):
        h=[]
        for q in p:
            while len(h)>1 and (h[-1][0]-h[-2][0])*(q[1]-h[-2][1])-(h[-1][1]-h[-2][1])*(q[0]-h[-2][0])<=0: h.pop()
            h.append(q)
        return h
    return np.array(half(p)[:-1]+half(p[::-1])[:-1])
def cands(P):
    """points of conv P where the distance to P can be maximal"""
    H=hull(P); N=np.roll(H,-1,0); out=[]
    n=len(P); s=(P**2).sum(1)
    I,J=np.triu_indices(n,1); D=2*(P[J]-P[I]); r=s[J]-s[I]
    for h,m in zip(H,N):                       # bisector meets hull edge
        den=D@(m-h); ok=abs(den)>1e-12
        t=(r[ok]-D[ok]@h)/den[ok]; t=t[(t>=0)&(t<=1)]
        out.append(h+t[:,None]*(m-h))
    C=np.array(list(itertools.combinations(range(n),3)))
    a=2*(P[C[:,1]]-P[C[:,0]]); b=2*(P[C[:,2]]-P[C[:,0]])
    u=s[C[:,1]]-s[C[:,0]]; v=s[C[:,2]]-s[C[:,0]]; det=cross(a,b); ok=abs(det)>1e-12
    a,b,u,v,det=a[ok],b[ok],u[ok],v[ok],det[ok]
    c=np.stack([(u*b[:,1]-v*a[:,1])/det,(a[:,0]*v-b[:,0]*u)/det],1)
    ins=np.all(cross((N-H)[None],c[:,None]-H[None])>=0,axis=1)
    out.append(c[ins]); return np.concatenate(out)
def dist(X,P): return np.sqrt(((X[:,None]-P[None])**2).sum(2)).min(1)
def d(P): return dist(cands(P),P).max()
def ratio(P):
    n=len(P); I,J=np.triu_indices(n); M=(P[I]+P[J])   # A+A
    M=np.unique(M.round(12),axis=0)
    return d(M)/d(P)
def descent(P,x,D):
    n=len(P); f=lambda S:(P[S]**2).sum()-((P[S].sum(0)-2*x)**2).sum()
    for S in map(list,itertools.combinations(range(n),3)):
        try: w=np.linalg.solve(np.vstack([P[S].T,np.ones(3)]),np.append(x,1))
        except np.linalg.LinAlgError: continue
        if w.min()>=0: break
    else: return None
    if w.max()>=.5: return 0
    c=dict(zip(S,2*w)); k=0
    while True:
        S=list(c); z=P[S].sum(0)-2*x; r=np.sqrt(((P-z)**2).sum(1)); assert r.min()<=D+1e-9
        if r[S].min()<=D: return k
        t=int(r.argmin()); V=S+[t]; cc=np.array([c[i] for i in S]+[0.])
        l=np.linalg.svd(np.vstack([P[V].T,np.ones(4)]))[2][3]
        if l[3]<0: l=-l
        th,i=min(((1-cc[i])/l[i] if l[i]>0 else -cc[i]/l[i],i) for i in range(4) if abs(l[i])>1e-13)
        cc=cc+th*l; k+=1
        assert cc.min()>-1e-9 and cc.max()<1+1e-9
        if l[i]>0: return k                    # weight 1: 2x-v in conv
        c2={V[j]:cc[j] for j in range(4) if j!=i}
        assert f(list(c2))<f(S)-1e-15; c=c2
if __name__=="__main__":
    t0=time.time(); best=0; runs=0; steps={}
    while time.time()-t0<T:
        n=int(rng.integers(3,9)); kind=rng.integers(4)
        P=rng.normal(size=(n,2))
        if kind==1: P[:,1]*=.1
        if kind==2: P=np.sort(rng.random((n,1)),0)*[[3,0]]+rng.normal(size=(n,2))*[[.1,.3]]
        if kind==3: P=rng.integers(-4,5,size=(n,2))+1e-3*rng.normal(size=(n,2))
        cur=ratio(P); s=.3
        for _ in range(250):
            Q=P+s*rng.normal(size=P.shape)*(rng.random((n,1))<.5); q=ratio(Q)
            if q>=cur: P,cur=Q,q
            else: s=max(s*.97,1e-5)
        best=max(best,cur); runs+=1
        D=d(P); H=hull(P)
        for _ in range(100):
            k=descent(P,rng.dirichlet(np.ones(len(H))*.7)@H,D); steps[k]=steps.get(k,0)+1
    print("runs",runs,"best d(A+A)/d(A) =",best,"descent step histogram",steps)
