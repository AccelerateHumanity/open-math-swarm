"""Referee's own test. Tables: outer parallel body of a polygon (radius eps), then
x -> x/sqrt(1+eps|x|^2) (Remark 4.4 of the paper), normalised to length 1.
(a) billiard maps converge at good points, marked point at a corner and off it;
(b) Step 4: recover the marked polygon from psi_beta(q, .) at a single q."""
import numpy as np
def poly(rng,n):
    while True:
        a=np.sort(rng.uniform(0,2*np.pi,n)); g=np.diff(np.r_[a,a[0]+2*np.pi])
        if g.min()>.35 and g.max()<2.6: break
    V=np.c_[1.4*np.cos(a),np.sin(a)]; return V-V.mean(0)
def arc(X):                     # dense polyline, arclength parametrised, length 1
    s=np.r_[0,np.cumsum(np.hypot(*np.diff(X,axis=0).T))]; return s/s[-1],X/s[-1]
def table(V,eps,mark,N=20000):  # mark in [0,1): fraction along edge 0 (0 = corner)
    n=len(V); P=[]; ang=[np.arctan2(*(V[(i+1)%n]-V[i])[::-1]) for i in range(n)]
    for i in range(n):
        m=lambda j:np.array([np.sin(ang[j]),-np.cos(ang[j])])*eps
        t=np.linspace(0,1,N)[:,None]
        P.append((1-t)*(V[i]+m(i))+t*(V[(i+1)%n]+m(i)))
        if eps:
            d=(ang[(i+1)%n]-ang[i])%(2*np.pi); th=ang[i]+d*np.linspace(0,1,N//4)
            P.append(V[(i+1)%n]+eps*np.c_[np.sin(th),-np.cos(th)])
    k=int(mark*(N-1)); X=np.vstack(P); X=np.vstack([X[k:],X[:k+1]])
    X=X[np.r_[True,np.hypot(*np.diff(X,axis=0).T)>1e-14]]
    return arc(X/np.sqrt(1+eps*(X**2).sum(1))[:,None])
def seg(c,q): return min(max(np.searchsorted(c[0],q%1,'right')-1,0),len(c[0])-2)
def pt(c,q):
    i=seg(c,q); d=c[1][i+1]-c[1][i]; L=c[0][i+1]-c[0][i]
    return c[1][i]+d*((q%1)-c[0][i])/L, d/np.hypot(*d)
def psi(c,q,p):
    x,T=pt(c,q); u=p*T+np.sqrt(1-p*p)*np.array([-T[1],T[0]])
    D=c[1]-x; f=u[0]*D[:,1]-u[1]*D[:,0]; g=D@u   # sign change with g>0
    j=np.where((f[:-1]*f[1:]<=0)&(g[:-1]+g[1:]>1e-6))[0]; j=j[np.argmax(g[j])]
    Q=c[0][j]+(c[0][j+1]-c[0][j])*f[j]/(f[j]-f[j+1]); d=c[1][j+1]-c[1][j]
    return Q%1,float(u@d/np.hypot(*d))
rng=np.random.default_rng(7)
for n,mark in ((3,0),(4,.37),(5,0),(7,.6)):
    V=poly(rng,n); B=table(V,0,mark); per=np.hypot(*(np.roll(V,-1,0)-V).T)
    C=np.cumsum(per)/per.sum(); C=(C-mark*per[0]/per.sum())%1
    far=lambda q:np.abs((q-C+.5)%1-.5).min()>.02
    pts=[]
    while len(pts)<150:
        q,p=rng.random(),rng.uniform(-.95,.95)
        if far(q) and far(psi(B,q,p)[0]): pts.append((q,p))
    ref=[psi(B,*x) for x in pts]
    for eps in (1e-2,1e-3,1e-4):
        A=table(V,eps,mark); e=[(abs((a-c+.5)%1-.5),abs(b-d)) for (a,b),(c,d) in zip([psi(A,*x) for x in pts],ref)]
        print(n,mark,eps,"max dQ %.1e  max dP %.1e"%tuple(np.max(e,0)))
    # (b) reconstruct from one non-corner q
    q=next(x for x in rng.random(99) if far(x)); x0,T=pt(B,q); err=0
    for p in rng.uniform(-.999,.999,400):
        Q,P=psi(B,q,p)
        if not far(Q): continue
        w=np.exp(1j*(np.arccos(p)+np.arccos(np.clip(P,-1,1)))); t=pt(B,Q)[1]
        err=max(err,abs(w-complex(*t)/complex(*T)))
    print("   tangent recovery error %.1e"%err)
