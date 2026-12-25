"""Numerical check of d(K_eps,T) = n + C eps^2 + O(eps^3), K_eps with support function |v| + eps*g(v), g odd.
F(x) = sum_i h(-nu_i), nu_i = gradients of the barycentric coordinates of the simplex x, x_i in the boundary of K.
Prediction: C = min over regular simplices of max over beta of  2 sum_ij <nu_i,beta_j><nu_j,beta_i>
subject to beta - H N beta = gamma (solved by pseudo-inverse: the kernel is the rotations)."""
import numpy as np, sys
from scipy.optimize import minimize
rng=np.random.default_rng(1)
def nus(x):
    n=x.shape[1]; A=np.hstack([x,np.ones((n+1,1))]); return np.linalg.inv(A).T[:, :n]
def make(n,terms):
    # g = p5(v)/|v|^4, p5 = sum c*Re/Im((a.v)^5) with a complex null vectors -> harmonic of degree 5
    def p(v): return sum((c*(v@a)**5).real for c,a in terms)
    def dp(v): return sum(np.outer(5*c*(v@a)**4,a).real for c,a in terms)
    def g(v): r=np.linalg.norm(v,axis=1); return p(v)/r**4
    def dg(v): r=np.linalg.norm(v,axis=1); return dp(v)/r[:,None]**4-4*(p(v)/r**6)[:,None]*v
    return g,dg
def null(n):
    a=rng.normal(size=n); b=rng.normal(size=n); a/=np.linalg.norm(a); b-=a*(a@b); b/=np.linalg.norm(b); return a+1j*b
def regular(n):
    E=np.eye(n+1)-1/(n+1); U,s,V=np.linalg.svd(E); P=E@V[:n].T; return P/np.linalg.norm(P,axis=1)[:,None]
def Cpred(R0,g,dg):
    x=R0; m,n=x.shape; nu=nus(x); 
    N=np.zeros((m*n,m*n)); H=np.zeros((m*n,m*n))
    for i in range(m):
        r=np.linalg.norm(nu[i]); u=nu[i]/r
        H[i*n:i*n+n,i*n:i*n+n]=(np.eye(n)-np.outer(u,u))/r
        for j in range(m): N[i*n:i*n+n,j*n:j*n+n]=-np.outer(nu[j],nu[i])
    gam=dg(nu).ravel(); B=np.eye(m*n)-H@N
    beta,res,rk,_=np.linalg.lstsq(B,gam,rcond=1e-9)
    return -2*beta@N@beta, np.abs(B@beta-gam).max(), abs(g(nu).sum())
def Fmin(n,g,dg,eps,starts,x0s=None):
    m=n+1
    def F(z):
        u=z.reshape(m,n); u=u/np.linalg.norm(u,axis=1)[:,None]
        x=u+eps*dg(u)
        try: nu=nus(x)
        except np.linalg.LinAlgError: return 1e3
        return (np.linalg.norm(nu,axis=1)-eps*g(nu)).sum()
    best=9e9
    for s in range(starts):
        z=(regular(n)@np.linalg.qr(rng.normal(size=(n,n)))[0]).ravel() if s%2 else rng.normal(size=m*n)
        r=minimize(F,z,method='BFGS',options={'gtol':1e-9}); best=min(best,r.fun)
    return best
for n in (2,3):
    terms=[(1,null(n))] if n==2 else [(0.5,null(n)),(0.7j,null(n)),(0.4,null(n))]
    g,dg=make(n,terms)
    f=lambda q:Cpred(regular(n)@np.linalg.qr(q.reshape(n,n))[0],g,dg)
    print('n',n,'residuals (solvability, sum g):',f(rng.normal(size=n*n))[1:])
    cand=sorted(((f(q)[0],i,q) for i,q in enumerate(rng.normal(size=(6000,n*n)))),key=lambda t:t[0])[:12]
    C=min(minimize(lambda q:f(q)[0],q,method='Nelder-Mead',options={'maxiter':4000,'fatol':1e-10}).fun for _,_,q in cand)
    print(' predicted C',C)
    for eps in (.02,.01,.005): print('  eps',eps,'(Fmin-n)/eps^2 =',(Fmin(n,g,dg,eps,60)-n)/eps**2)
