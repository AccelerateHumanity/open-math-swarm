import numpy as np, scipy.linalg as sl, sys, time
# maximize ||AZB||/||ZAB||, Z=Q diag(d) Q*, a,b = cumsum(x^2); norms: Schatten p or Ky Fan k
def norm(M,kind,v):
    U,s,Vh=np.linalg.svd(M)
    if kind=='p':
        m=s[0]; t=s/m; N=(t**v).sum()**(1/v); g=(t/N)**(v-1); return m*N,(U*g)@Vh
    g=np.zeros(len(s)); g[:v]=1; return s[:v].sum(),(U*g)@Vh
def fg(P,kind,v):
    Q,d,x,y=P; a=np.cumsum(x*x); b=np.cumsum(y*y)
    Z=(Q*d)@Q.conj().T
    n1,G1=norm(a[:,None]*Z*b,kind,v); n2,G2=norm(Z*(a*b),kind,v)
    G1=G1/n1; G2=G2/n2
    GZ=a[:,None]*G1*b-G2*(a*b)
    ga=(G1.conj()*Z*b).sum(1).real-(G2.conj()*Z*b).sum(0).real
    gb=(G1.conj()*(a[:,None]*Z)).sum(0).real-(G2.conj()*Z*a).sum(0).real
    gx=2*x*np.cumsum(ga[::-1])[::-1]; gy=2*y*np.cumsum(gb[::-1])[::-1]
    H=Q.conj().T@GZ@Q
    gd=np.diag(H).copy()
    # dZ=Q[K,D]Q*, Re tr(H^* (KD-DK)) => grad K = H D^* - D^* H, skew part
    T=H*d.conj()-d.conj()[:,None]*H; T=(T-T.conj().T)/2
    return np.log(n1/n2),(T,gd,gx,gy)
ip=lambda g,h:sum(np.vdot(s,t).real for s,t in zip(g,h))
def step(P,D,t):
    Q=P[0]@sl.expm(t*D[0]); 
    return (Q,P[1]+t*D[1],P[2]+t*D[2],P[3]+t*D[3])
def lbfgs(P,kind,v,it=300,m=15,tol=1e-9):
    f,g=fg(P,kind,v); S=[];
    for k in range(it):
        q=list(g); al=[]
        for s,y,r in reversed(S):
            a=r*ip(s,q); al.append(a); q=[u-a*w for u,w in zip(q,y)]
        if S: s,y,r=S[-1]; c=1/(r*ip(y,y)); q=[c*u for u in q]
        for (s,y,r),a in zip(S,reversed(al)):
            b=r*ip(y,q); q=[u+(a-b)*w for u,w in zip(q,s)]
        D=q; sl0=ip(g,D)
        if sl0<=0: D=list(g); sl0=ip(g,g); S=[]
        if sl0<tol*1e-3: break
        t=1 if S else min(1,.1/np.sqrt(sl0)); 
        nd=np.sqrt(ip(D,D)); t=min(t,1/nd)
        ok=False
        for _ in range(25):
            P2=step(P,D,t); f2,g2=fg(P2,kind,v)
            if np.isfinite(f2) and f2>=f+1e-4*t*sl0: ok=True;break
            t*=.4
        if not ok:
            if S: S=[];continue
            break
        s=[t*u for u in D]; y=[u-w for u,w in zip(g,g2)]; sy=ip(s,y)
        if sy>1e-14: S.append((s,y,1/sy)); S=S[-m:]
        P,f,g=P2,f2,g2
        # rescale
        P=(P[0],P[1],P[2],P[3])
    return P,f
def rnd(n,r,mode):
    Q=np.linalg.qr(r.normal(size=(n,n))+1j*r.normal(size=(n,n)))[0]
    d=r.normal(size=n)+1j*r.normal(size=n)
    if mode==1: d=d/abs(d)*np.exp(r.normal(size=n)*1.5)
    if mode==2: d=d.real+0j; Q=np.linalg.qr(r.normal(size=(n,n)))[0]+0j
    x=np.exp(r.normal(size=n)*r.uniform(.2,2)); y=np.exp(r.normal(size=n)*r.uniform(.2,2))
    if mode==3: x*=r.random(n)<.5; y*=r.random(n)<.5; x[-1]=y[-1]=1
    return Q,d,x,y
if __name__=='__main__':
    n=int(sys.argv[1]); T=float(sys.argv[2]); seed=int(sys.argv[3]); r=np.random.default_rng(seed)
    best={}; t0=time.time(); c=0
    while time.time()-t0<T:
        P=rnd(n,r,c%4); c+=1
        for p in (4,16,64,256):
            P,f=lbfgs(P,'p',p,150)
            U=np.exp(f)
            if U>best.get(p,(0,))[0]: best[p]=(U,P)
        a=np.cumsum(P[2]**2);b=np.cumsum(P[3]**2);Z=(P[0]*P[1])@P[0].conj().T
        s1=np.cumsum(np.linalg.svd(a[:,None]*Z*b)[1]);s2=np.cumsum(np.linalg.svd(Z*(a*b))[1])
        for k in range(n):
            if s1[k]/s2[k]>best.get('k%d'%(k+1),(0,))[0]: best['k%d'%(k+1)]=(s1[k]/s2[k],P)
    print(n,c,{k:round(v[0],5) for k,v in best.items()})
    import pickle; pickle.dump(best,open(f'/root/lab/tmp/mono_{n}_{seed}.pkl','wb'))
