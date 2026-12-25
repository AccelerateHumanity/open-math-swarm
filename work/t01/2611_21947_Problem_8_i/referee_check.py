import os
os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(77)
def nus(x):
    m,n=x.shape; return np.linalg.inv(np.vstack([x.T,np.ones(m)]))[:, :n]
def rot(n): return np.linalg.qr(rng.normal(size=(n,n)))[0]
# --- A: algebra
for n in (2,3,4,6):
    m=n+1;x=rng.normal(size=(m,n));nu=nus(x);t=rng.normal(size=(m,n));s=1e-6
    Nt=-np.einsum('ij,kj,kl->il',nu,t,nu)
    fd=(nus(x+s*t)-nus(x-s*t))/(2*s)
    y=x+.3*t;B=(np.hstack([x,np.ones((m,1))])@np.linalg.inv(np.vstack([y.T,np.ones(m)]))) if 0 else None
    Lx=np.linalg.inv(np.vstack([x.T,np.ones(m)]));Ly=np.linalg.inv(np.vstack([y.T,np.ones(m)]))
    B=Lx@np.vstack([y.T,np.ones(m)])-np.eye(m)
    print('A',n,abs(nu.sum(0)).max(),(nu*x).sum()-n,abs(Nt-fd).max()/abs(fd).max(),abs(Ly-np.linalg.inv(np.eye(m)+B)@Lx).max())
# --- B: interpolation rank, k=2n+2 random lines and worst count, n=2,3 (monomials of degree 2m0)
import itertools
for n in (2,3):
    d=2*(2*n+2); ex=np.array([e for e in itertools.product(range(d+1),repeat=n) if sum(e)==d]);k=2*n+2
    V=rng.normal(size=(k,n));V/=np.linalg.norm(V,axis=1)[:,None]
    rows=[]
    for v in V:
        p=np.prod(v**ex,axis=1)
        g=np.stack([ex[:,i]*np.prod(v**np.maximum(ex-np.eye(n,dtype=int)[i],0),axis=1) for i in range(n)])
        rows+=list(g-(d-1)*np.outer(v,p))
    R=np.array(rows)*np.sqrt(np.array([1.0]*len(ex)));R/=np.maximum(1e-300,np.linalg.norm(R,axis=0))
    print('B',n,k*n,np.linalg.matrix_rank(R,tol=1e-9),np.linalg.svd(R)[1][-1])
# --- C: global test. body h=|v|+c.(Av)^4/|v|^3, all criticals found, true bump g, global minimisation, n=3
def body(n,q,c0):
    A=rng.normal(size=(q,n)); A/=np.linalg.norm(A,axis=1)[:,None]; c=rng.uniform(-c0,c0,q)
    def h(v): r=np.linalg.norm(v,axis=-1); return r+((v@A.T)**4)@c/r**3
    def dh(v):
        r=np.linalg.norm(v,axis=-1)[...,None]; s=v@A.T
        return v/r+(4*c*s**3)@A/r**3-3*((s**4)@c)[...,None]*v/r**5
    def Hh(v):
        e=1e-5*np.linalg.norm(v); return np.array([(dh(v+e*d)-dh(v-e*d))/(2*e) for d in np.eye(n)])
    return h,dh,Hh
def lin(x,Hh):
    m,n=x.shape;nu=nus(x);N=-np.einsum('jp,iq->ipjq',nu,nu).reshape(m*n,m*n);H=np.zeros_like(N)
    for i in range(m):H[i*n:i*n+n,i*n:i*n+n]=Hh(nu[i])
    return nu,N,H
def crit(n,h,dh,Hh,T):
    m=n+1;F=[]
    U,_,_=np.linalg.svd(np.eye(m)-1/m)
    for _ in range(T):
        x=U[:,:n]*np.sqrt(m/n)@rot(n)+.2*rng.normal(size=(m,n));ok=0
        for it in range(80):
            nu,N,H=lin(x,Hh);r=(x-dh(nu)).ravel()
            if np.linalg.norm(r)<1e-11: ok=1;break
            st=np.linalg.lstsq(np.eye(m*n)-H@N,r,rcond=None)[0];st*=min(1,.3/np.linalg.norm(st));x=x-st.reshape(m,n)
            if not np.isfinite(x).all() or np.linalg.norm(x)>50:break
        if not ok: continue
        def same(y):
            D=np.linalg.norm(x[:,None]-y[None],axis=2).min(1).max();E=np.linalg.norm(x[:,None]+y[None],axis=2).min(1).max();return min(D,E)<1e-5
        if not any(same(y) for y in F):F.append(x)
    return F
for n in (3,4,5):
    m=n+1;h,dh,Hh=body(n,8,.12 if n==3 else .08)
    v=rng.normal(size=(200,n));print('convex',min(np.sort(np.linalg.eigvalsh(Hh(a/np.linalg.norm(a))))[1] for a in v))
    X=crit(n,h,dh,Hh,1500 if n==3 else 150)
    L=[];G=[];
    for x in X:
        nu,N,H=lin(x,Hh);B=np.eye(m*n)-H@N;a=np.zeros((m,m))
        for i,s in zip(range(4),(1,-1,1,-1)):a[i,(i+1)%4]=a[(i+1)%4,i]=s
        b=np.linalg.lstsq(nu,a,rcond=None)[0].T.ravel();ga=(b-H@N@b).reshape(m,n)
        assert abs(-b@N@b-8)<1e-8 and abs((ga*nu).sum(1)).max()<1e-7
        L.append(nu/np.linalg.norm(nu,axis=1)[:,None]);G.append(ga)
    Ls=np.vstack(L);Gs=np.vstack(G);C=abs(Ls@Ls.T)-2*np.eye(len(Ls));ang=np.arccos(min(1,C.max()))
    print('C',n,'criticals mod sign',len(X),'min angle between normal lines',ang,'conds',[round(np.linalg.cond(np.eye(m*n)-lin(x,Hh)[2]@lin(x,Hh)[1]),1) for x in X])
    # local test with g=<gamma_i,.> near line i; analytic gradient-free of bumps
    for x,ga,l in zip(X[:6],G,L):
        o=[]
        for sg in (1,-1):
            for eps in (1e-4,2e-5):
                f=lambda z:(lambda u:(lambda V:(h(V).sum()-eps*(ga*V).sum()))(nus(dh(u)+eps*ga)))(z.reshape(m,n))
                r=min((minimize(f,(sg*l+rng.normal(size=l.shape)*3*eps*k).ravel(),method='BFGS',options={'gtol':1e-11,'eps':1e-6*0+1e-7}) for k in (0,1,2)),key=lambda r:r.fun)
                o.append(round((r.fun-n)/eps**2,2))
        print('  local (F-n)/eps^2 at +x,-x:',o)
    if n==3:
        # true bump: psi(c)=s((1-c^2)/w^2), 1 inside angle w/2, 0 outside w
        w=ang/2*.95
        def psi(t):
            q=np.clip((t/w-.5)/.5,0,1);return 1-q**4*(35-84*q+70*q*q-20*q**3)
        def dpsi(t):
            q=np.clip((t/w-.5)/.5,0,1);return -140*q**3*(1-q)**3/(.5*w)
        def g(V):
            r=np.linalg.norm(V,axis=-1)[...,None];s=np.sqrt(np.maximum(0,1-(V@Ls.T/r)**2));return (psi(s)*(V@Gs.T)).sum(-1)
        def dg(V):
            r=np.linalg.norm(V,axis=-1)[...,None];c=V@Ls.T/r;s=np.sqrt(np.maximum(1e-30,1-c*c));lin_=V@Gs.T
            # grad s = -(c/s) grad c, grad c=(L - c v/r)/r
            k=dpsi(s)*lin_*(-c/s)/r
            return psi(s)@Gs+k@Ls-(k*c).sum(-1)[...,None]*V/r
        z=rng.normal(size=(5,3));e=1e-6;z=np.vstack([z,Ls[:3]+w*.7*rng.normal(size=(3,3))/1.7])
        print('  grad check',abs(np.stack([(g(z+e*d)-g(z-e*d))/(2*e) for d in np.eye(3)],-1)-dg(z)).max())
        gm=np.linalg.norm(Gs,axis=1).max()
        for eps in (.02*w/gm*1,.005*w/gm):
            sm=9
            for v in rng.normal(size=(3000,3)):
                v/=np.linalg.norm(v);f=lambda y:dh(y)+eps*dg(y);HH=np.array([(f(v+1e-6*d)-f(v-1e-6*d))/2e-6 for d in np.eye(3)]);sm=min(sm,np.sort(np.linalg.eigvalsh((HH+HH.T)/2))[1])
            def f(z):
                u=z.reshape(4,3)
                try:V=nus(dh(u)+eps*dg(u))
                except Exception:return 9e9
                return h(V).sum()-eps*g(V).sum()
            best=[]
            for x,l in zip(X,L):
                for sg in (1,-1):
                    for k in (0,1,3):best.append(minimize(f,(sg*l+rng.normal(size=l.shape)*k*eps*gm).ravel(),method='BFGS',options={'gtol':1e-10}).fun)
            loc=min(best);gl=[]
            for _ in range(60):
                U=np.linalg.svd(np.eye(4)-.25)[0][:,:3]@rot(3);gl.append(minimize(f,U.ravel(),method='BFGS',options={'gtol':1e-9}).fun)
            print('  global n=3 eps',eps,'min curvature seen',sm,'(minF-3)/eps^2 from criticals',(loc-3)/eps**2,'multistart',(min(gl)-3)/eps**2)
