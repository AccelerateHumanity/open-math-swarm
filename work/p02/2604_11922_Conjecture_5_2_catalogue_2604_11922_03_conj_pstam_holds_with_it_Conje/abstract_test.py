# Abstract test: A,B doubly stochastic with A A^T + B B^T <= I on 1^perp.
# Is ||A u + B v||_p^p <= ||u||_p^p + ||v||_p^p for mean-zero u,v, p in (1,2)?
import numpy as np, itertools
from scipy.optimize import minimize
rng=np.random.default_rng(1)
def ds(n,k):
    perms=[rng.permutation(n) for _ in range(k)]; w=rng.dirichlet(np.ones(k)*0.3)
    M=np.zeros((n,n))
    for wi,p in zip(w,perms): M[np.arange(n),p]+=wi
    return M
def scale(A,B,n):
    J=np.ones((n,n))/n; Q=np.eye(n)-J
    # find c: c^2 * lambda_max(Q (A0 A0^T + B0 B0^T) Q) = 1 where A0=A-J
    A0=A-J;B0=B-J; lam=np.linalg.eigvalsh(Q@(A0@A0.T+B0@B0.T)@Q).max()
    c=min(1.0,1/np.sqrt(lam)) if lam>0 else 1
    return J+c*A0, J+c*B0
def ratio(x,A,B,p,n):
    u=x[:n]-x[:n].mean(); v=x[n:]-x[n:].mean()
    den=np.sum(abs(u)**p)+np.sum(abs(v)**p)
    return np.sum(abs(A@u+B@v)**p)/den
best=0
for trial in range(3000):
    n=rng.integers(3,6); p=rng.choice([1.1,1.3,1.5,1.7,1.9])
    A,B=scale(ds(n,rng.integers(1,4)),ds(n,rng.integers(1,4)),n)
    if A.min()< -1e-12 or B.min()< -1e-12: continue
    f=lambda x:-ratio(x,A,B,p,n)
    r=max(-minimize(f,rng.standard_normal(2*n),method='Nelder-Mead',options={'maxiter':4000,'xatol':1e-10,'fatol':1e-12}).fun for _ in range(3))
    if r>best: best=r; print(trial,n,p,r,flush=True)
    if r>1+1e-6:
        print("VIOLATION",n,p,r); np.save('viol.npy',np.array([A,B])); break
