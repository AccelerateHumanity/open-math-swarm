# Numerical test of the construction in writeup.md (not part of the proof).
# h(l)=|l|+delta*even ridge polynomial; find critical simplices of sum h(l_i)-log|det|; build odd o; minimise Lambda over simplices in C_eps.
import numpy as np, sys
from scipy.optimize import least_squares, minimize
n=int(sys.argv[1]); delta=float(sys.argv[2]); starts=int(sys.argv[3]); rg=np.random.default_rng(int(sys.argv[4]) if len(sys.argv)>4 else 1)
class Ridge: # sum c_m |l|^(1-p) (w_m.l)^p
    def __init__(s,W,c,p): s.W,s.c,s.p=W,c,p
    def val(s,L): r=np.linalg.norm(L,axis=-1); return ((L@s.W.T)**s.p@s.c)*r**(1-s.p)
    def grad(s,L):
        r=np.linalg.norm(L,axis=-1,keepdims=True); t=L@s.W.T; p=s.p
        return (p*t**(p-1)*s.c)@s.W*r**(1-p)+(1-p)*r**(-1-p)*L*((t**p@s.c)[...,None])
class Sum:
    def __init__(s,*a): s.a=a
    def val(s,L): return sum(c*f.val(L) for c,f in s.a)
    def grad(s,L): return sum(c*f.grad(L) for c,f in s.a)
class Norm:
    val=staticmethod(lambda L:np.linalg.norm(L,axis=-1)); grad=staticmethod(lambda L:L/np.linalg.norm(L,axis=-1,keepdims=True))
nw=40; W=rg.normal(size=(nw,n)); W/=np.linalg.norm(W,axis=1)[:,None]
ev=Ridge(W,rg.normal(size=nw)/nw**.5,int(sys.argv[6]) if len(sys.argv)>6 else 6)
def mincurv(f,N=3000): # smallest tangential Hessian eigenvalue on the sphere (must be >0 for convexity)
    m=9e9
    for _ in range(N):
        u=rg.normal(size=n); u/=np.linalg.norm(u); H=np.array([(f.grad(u+1e-5*d)-f.grad(u-1e-5*d))/2e-5 for d in np.eye(n)]); m=min(m,np.linalg.eigvalsh((H+H.T)/2+9*np.outer(u,u))[0])
    return m
h=Sum((1,Norm),(delta,ev))
print('min curvature radius of h',mincurv(h))
full=lambda L:np.vstack([L,-L.sum(0)])
def psi_grad(x): # gradient wrt first n rows
    L=x.reshape(n,n); G=h.grad(full(L)); return ((G[:n]-G[n])-np.linalg.inv(L).T).ravel()
def hess(F,x,e=1e-5): return np.array([(F(x+e*d)-F(x-e*d))/(2*e) for d in np.eye(len(x))])
crit=[]
reg=np.linalg.qr(np.c_[np.ones(n+1),rg.normal(size=(n+1,n))])[0][:,1:]
for _ in range(starts):
    R=np.linalg.qr(rg.normal(size=(n,n)))[0]; L=(reg@R)[:n]; x=(L*n/(np.linalg.norm(full(L),axis=1).sum())).ravel()
    r=least_squares(psi_grad,x,xtol=1e-15,ftol=1e-15,gtol=1e-15)
    if np.abs(r.fun).max()>1e-10: continue
    F=full(r.x.reshape(n,n)); same=lambda A,B:all(min(np.linalg.norm(a-b) for b in B)<1e-4 for a in A)
    if not any(same(F,C) or same(-F,C) for C in crit): crit.append(F)
print('critical simplices mod +-:',len(crit)); 
dirs=np.vstack(crit); U=dirs/np.linalg.norm(dirs,axis=1)[:,None]; g=np.abs(U@U.T)-np.eye(len(U)); print('max |cos| between directions',g.max(), 'Phi=n check',max(abs(h.val(C).sum()-n) for C in crit))
# conditions for o
rowsG=[];rhs=[];pred=[]; idx=[]
P=17 if n>2 else 15; M=400 if n>2 else 60; Wo=rg.normal(size=(M,n)); Wo/=np.linalg.norm(Wo,axis=1)[:,None]
ps=list(range(P,2,-2))
def gradmat(l): # n x (M*len(ps)) matrix of gradients of basis
    r=np.linalg.norm(l); u=l/r; t=Wo@u; return np.hstack([(p*t**(p-1))*Wo.T+(1-p)*np.outer(u,t**p) for p in ps])
for C in crit:
    x=C[:n].ravel(); L=C[:n]; Li=np.linalg.inv(L)
    A=hess(lambda x:(lambda G:(G[:n]-G[n]).ravel())(h.grad(full(x.reshape(n,n)))),x); A=(A+A.T)/2
    E=np.eye(n*n).reshape(n*n,n,n); X=[Li@e for e in E]; B=np.array([[np.trace(a@b) for b in X] for a in X])
    tr=np.array([np.trace(a) for a in X]); N=np.linalg.svd(tr[None])[2][1:].T
    from scipy.linalg import eigh
    w,V=eigh(N.T@B@N,N.T@A@N); mu=w[-1]; v=N@V[:,-1]; assert mu>0; pred.append((np.linalg.eigvalsh(A+B)[np.abs(np.linalg.eigvalsh(A+B)).argmin()],mu,2*mu/(1+mu)**2))
    ev_=np.linalg.eigvalsh(A+B); idx.append(int((ev_<0).sum()))
    gk=(A@v).reshape(n,n) # functional eta-> sum gk[i].eta_i on first n rows
    Gs=[gradmat(l) for l in C]
    for i in range(n): rowsG.append(Gs[i]-Gs[n]); rhs.append(gk[i])
print('Morse indices',sorted(idx),'alternating sum',sum((-1)**i for i in idx))
Mx=np.vstack(rowsG); y=np.hstack(rhs); c=np.linalg.lstsq(Mx,y,rcond=1e-13)[0]; print('interpolation residual',np.abs(Mx@c-y).max(),'coef',np.abs(c).max())
print('min |Hess eig|, mu range, predicted lower bound of (d-n)/eps^2:',min(abs(p[0]) for p in pred),min(p[1] for p in pred),max(p[1] for p in pred),min(p[2] for p in pred))
o=Sum(*[(1,Ridge(Wo,c[j*M:(j+1)*M],p)) for j,p in enumerate(ps)])
S2=rg.normal(size=(4000,n)); om=np.abs(o.val(S2/np.linalg.norm(S2,axis=1)[:,None])).max(); print('max|o| on sphere',om)
for eps in [float(t) for t in sys.argv[5].split(',')]:
    he=Sum((1,h),(eps,o))
    def Lam(z):
        u=z.reshape(n+1,n); s=he.grad(u)
        try: L=np.linalg.inv(np.c_[s,np.ones(n+1)])[:n].T
        except np.linalg.LinAlgError: return 1e3
        return he.val(-L).sum()
    st=[sg*C for C in crit for sg in(1,-1)]
    for _ in range(40): st.append(reg@np.linalg.qr(rg.normal(size=(n,n)))[0])
    vals=[]; mins=[]; print('min curvature radius of h+eps*o',mincurv(he,500))
    for z in st:
        z=np.array(z)/np.linalg.norm(z,axis=1)[:,None]
        r=minimize(Lam,z.ravel(),method='BFGS',options=dict(gtol=1e-12)); r=minimize(Lam,r.x,method='Nelder-Mead',options=dict(xatol=1e-10,fatol=1e-15,maxiter=600)); vals.append(r.fun); mins.append(r.x)
    vals=np.array(vals); k=2*len(crit); 
    print('eps',eps,'min (Lambda-n)/eps^2 near critical:',(vals[:k].min()-n)/eps**2,' from random starts:',(vals[k:].min()-n)/eps**2,flush=True)

    # where is the minimiser from random starts? Newton on Psi from there: is it a critical simplex that the search above missed?
    j=k+int(vals[k:].argmin()); u=mins[j].reshape(n+1,n); sv=he.grad(u); L=np.linalg.inv(np.c_[sv,np.ones(n+1)])[:n].T
    r=least_squares(psi_grad,L[:n].ravel(),xtol=1e-15,ftol=1e-15,gtol=1e-15); F=full(r.x.reshape(n,n))
    known=[i for i,C in enumerate(crit) if same(F,C) or same(-F,C)]
    print('  best random-start simplex: |dPsi| before/after Newton',np.abs(psi_grad(L[:n].ravel())).max(),np.abs(r.fun).max(),'moved',np.linalg.norm(F-L),'known critical index',known,'O(l)',o.val(F).sum(),'Phi-n',h.val(F).sum()-n)
