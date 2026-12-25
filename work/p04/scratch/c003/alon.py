# search for weighted graphs violating lambda_min(G,tau) >= 2/3 lambda_min(G,sigma)
import numpy as np, sys, itertools, time
def parts(n,m=None):
    m=m or n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for p in parts(n-k,k): yield (k,)+p
def syt(la):
    n=sum(la); out=[]
    def rec(shape,seq):
        if sum(shape)==0: out.append(tuple(reversed(seq))); return
        for r in range(len(shape)):
            if shape[r]>0 and (r==len(shape)-1 or shape[r]>shape[r+1]):
                s=list(shape); s[r]-=1; rec(s,seq+[r])
    rec(list(la),[]); return out
def rep(la):
    T=syt(la); ix={t:i for i,t in enumerate(T)}; n=sum(la); d=len(T); S=[]
    for k in range(n-1):
        M=np.zeros((d,d))
        for t,i in ix.items():
            c=[0]*len(la); con=[]
            for r in t: con.append(c[r]-r); c[r]+=1
            a=con[k+1]-con[k]; M[i,i]=1/a
            u=list(t); u[k],u[k+1]=u[k+1],u[k]; u=tuple(u)
            if u!=t and u in ix: M[ix[u],i]=np.sqrt(1-1/a**2)
        S.append(M)
    tr={}
    for i in range(n-1):
        M=S[i]; tr[i,i+1]=M
        for j in range(i+2,n): M=S[j-1]@M@S[j-1]; tr[i,j]=M
    return np.array([np.eye(d)-tr[e] for e in itertools.combinations(range(n),2)])
n=int(sys.argv[1]); T=float(sys.argv[2]); rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 0)
P=[p for p in parts(n) if p!=(n,)]; R={p:rep(p) for p in P}
dom=lambda s,t: all(sum(s[:r])>=sum(t[:r]) for r in range(1,n+1))
pairs=[(s,t) for s in P for t in P if s!=t and dom(s,t)]
m=n*(n-1)//2
def soft(L,w,b):
    ev,U=np.linalg.eigh(np.tensordot(w,L,1)); x=np.exp(-b*(ev-ev[0])/ev.sum()*len(ev)); x/=x.sum()
    V=U*np.sqrt(x); g=np.einsum('eij,ik,jk->e',L,V,V,optimize=True); return ev[0],g
best={}
t0=time.time(); it=0
while time.time()-t0<T:
    s,t=pairs[rng.integers(len(pairs))]
    y=rng.normal(size=m)*rng.choice([.3,1,2]);  y[rng.random(m)<rng.choice([0,.3,.6])]=-4
    bb=9;
    for k in range(250):
        w=np.exp(y); w/=w.sum(); b=5*1.03**k
        a,ga=soft(R[t],w,b); c,gc=soft(R[s],w,b)
        if c<1e-9: break
        q=a/c
        if q<bb-1e-12: bb=q; bw=w.copy()
        g=(ga/a-gc/c)*w; nn=np.abs(g).max()
        if nn<1e-9: break
        y=np.clip(y-0.4*.985**k*g/nn,-14,5)
    it+=1
    if bb<best.get((s,t),(9,))[0]: best[s,t]=(bb,bw)
print('n',n,'runs',it,'pairs',len(pairs),len(best))
for k,v in sorted(best.items(),key=lambda x:x[1][0])[:12]:
    print(round(v[0],5),k,[round(x/max(v[1]),2) for x in v[1]])
