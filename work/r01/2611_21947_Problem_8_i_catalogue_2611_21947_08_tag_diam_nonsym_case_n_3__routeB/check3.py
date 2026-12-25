"""Numerical sanity check (n=3) of the perturbation theorem. Not part of the proof.
M: h(u)=(sum (l_k.u)^4)^(1/4)+0.3|u| random even; find all critical simplices, build odd f, minimise D."""
import sys,itertools,numpy as np,jax,jax.numpy as jnp
from scipy.optimize import minimize
jax.config.update("jax_enable_x64",True)
n=3; rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
L=rng.normal(size=(6,n)); L/=np.linalg.norm(L,axis=1)[:,None]; L=jnp.array(L)
def h(u): return jnp.sum((L@u)**4)**.25+0.3*jnp.sqrt(u@u)
dh=jax.grad(h); Hh=jax.hessian(h); I=jnp.eye(n)
ub=np.vstack([np.eye(n),-np.ones((1,n))]); ub=jnp.array(ub)
def G(a): 
    u=ub@a.reshape(n,n).T
    return (jnp.einsum('ia,ib->ab',u,jax.vmap(dh)(u))-I).ravel()
JG=jax.jit(jax.jacfwd(G)); G=jax.jit(G)
crit=[]
def key(u,w):
    return any(np.abs(np.abs(u@w.T)-np.linalg.norm(u,axis=1)[:,None]*np.linalg.norm(w,axis=1)[None]).min(1).max()<1e-6 for _ in [0])
for t in range(4000):
    a=np.linalg.qr(rng.normal(size=(n,n)))[0]@np.linalg.inv(np.array([[1,1,-1],[1,-1,1],[-1,1,1.]])).T*rng.uniform(.5,1.5)
    a=a.ravel()
    for it in range(60):
        g=np.array(G(a)); 
        if not np.isfinite(g).all() or np.abs(g).max()<1e-13: break
        s=np.linalg.lstsq(np.array(JG(a)),-g,rcond=None)[0]
        a=a+s*min(1,.4/np.linalg.norm(s))
    if np.isfinite(g).all() and np.abs(g).max()<1e-10:
        u=np.array(ub@a.reshape(n,n).T)
        if not any(key(u,w) for w,_ in crit): crit.append((u,t))
print("critical classes",len(crit),"last found at start",max(t for _,t in crit))
print("smallest |det DG|",min(abs(np.linalg.det(np.array(JG(np.linalg.lstsq(np.array(ub),u,rcond=None)[0].T.ravel())))) for u,_ in crit))
NF=900
feat=jnp.array(rng.normal(size=(NF,n)));feat=feat/jnp.linalg.norm(feat,axis=1)[:,None]; deg=jnp.array(rng.choice([3,5,7,9,11,13,15,17,19,21],size=NF)); wt=0.85**deg
def phi(u):
    r=jnp.sqrt(u@u); return r*wt*(feat@u/r)**deg
dphi=jax.jit(jax.jacfwd(phi))
A=np.vstack([np.array(dphi(u[i])).T for u,_ in crit for i in range(4)])
# basis of matrices a (zero diagonal, zero column sums): a_ij=<u_i,delta_j>, 8 parameters per simplex
bas=[]
for j in range(4):
    o=[i for i in range(4) if i!=j]
    for q in (1,2):
        m=np.zeros((4,4)); m[o[0],j]=1; m[o[q],j]=-1; bas.append(m)
bas=np.array(bas)
def gvec(u,P):
    de=np.linalg.lstsq(u,P,rcond=None)[0].T; y=-np.einsum('ij,jb->ib',P,u)
    return np.concatenate([de[i]-np.array(Hh(u[i]))@y[i] for i in range(4)])
Bm=np.zeros((12*len(crit),8*len(crit)))
for s_,(u,_) in enumerate(crit):
    for k in range(8): Bm[12*s_:12*s_+12,8*s_+k]=gvec(u,bas[k])
Q=np.einsum('kij,lji->kl',bas,bas)          # sum a_ij a_ji
W=np.linalg.pinv(A,rcond=1e-14)@Bm           # coefficients c as function of a
W=jnp.array(W);Q=jnp.array(Q);m_=len(crit)
def cost(p):
    q=jnp.einsum('sk,kl,sl->s',p.reshape(m_,8),Q,p.reshape(m_,8)); q=jnp.where(q>1e-9,q,1e-9)
    X_=W@p; return jnp.log(X_@X_)+jax.scipy.special.logsumexp(-8*jnp.log(q))/8
ew,ev=np.linalg.eigh(np.array(Q)); vc=jax.jit(jax.value_and_grad(cost)); best=None
for t in range(30):
    p0=np.concatenate([ev[:,ew>1e-9]@rng.normal(size=(ew>1e-9).sum()) for _ in crit])
    r=minimize(lambda p:[float(vc(p)[0]),np.array(vc(p)[1])],p0,jac=True,method='BFGS')
    if best is None or r.fun<best.fun: best=r
p=best.x; q=np.array([p[8*s_:8*s_+8]@np.array(Q)@p[8*s_:8*s_+8] for s_ in range(m_)])
c=jnp.array(W@p); p=p/float(jnp.linalg.norm(c)); q=q/float(c@c); c=c/jnp.linalg.norm(c)
data=[(crit[s_][0],-q[s_]) for s_ in range(m_)]
print("interp err",np.abs(A@c-Bm@p).max(),"lines",4*m_,"sum a_ij a_ji per simplex",q)
f=lambda u:phi(u)@c
print('max |D2f| on sample',max(float(np.abs(np.linalg.eigvalsh(np.array(jax.hessian(f)(jnp.array(x))))).max()) for x in [ (lambda z:z/np.linalg.norm(z))(rng.normal(size=n)) for _ in range(200)]))
X=rng.normal(size=(300,n));X/=np.linalg.norm(X,axis=1)[:,None]
print("max|f|",np.abs(np.array(jax.vmap(f)(X))).max())
def J(z,e):
    w=z[:12].reshape(4,3); rho=1/(1+z[12:]**2)
    he=lambda u:h(u)+e*f(u)
    v=jax.vmap(jax.grad(he))(w)*rho[:,None]
    B=(v[:3]-v[3]); U=jnp.linalg.inv(B).T; U=jnp.vstack([U,-U.sum(0)])
    return jnp.sum(jax.vmap(he)(-U))
vg=jax.jit(jax.value_and_grad(J)); 
def hess_min(e):
    ev=jax.vmap(lambda x:jnp.linalg.eigvalsh(jax.hessian(lambda u:h(u)+e*f(u))(x))[1])(jnp.array(X)); return float(ev.min())
for e in [float(x) for x in sys.argv[2].split(',')]:
    print("eps",e,"min curvature eigenvalue on sample",hess_min(e),"(h alone",hess_min(0.),")")
    if hess_min(e)<=0: continue
    pred=2*e*e*min(q); preds=np.repeat(2*e*e*q,2)
    fun=lambda z:[np.nan_to_num(float(q),nan=1e3) if k==0 else np.nan_to_num(np.array(q)) for k,q in enumerate(vg(z,e))]
    m=[]
    for u,s in data:
        for sg in (1,-1):
            r=minimize(fun,np.concatenate([sg*u.ravel(),np.zeros(4)]),jac=True,method='BFGS',options=dict(gtol=1e-11)); m.append(r.fun-n)
    print("  local minima minus 3 divided by predicted (smallest prediction",pred,"):",np.round(np.array(m)/preds,3))
    best=9
    for t in range(600):
        z=np.concatenate([rng.normal(size=12),rng.normal(size=4)*.3]); r=minimize(fun,z,jac=True,method='BFGS',options=dict(gtol=1e-10,maxiter=400))
        best=min(best,r.fun-n)
    print("  600 random starts: min d-3 =",best,"ratio",best/pred,flush=True)
