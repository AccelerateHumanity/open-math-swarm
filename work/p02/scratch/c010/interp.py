# test: with x=roots a, y=roots b, c = a[+]b, Jacobians A=dc/da, B=dc/db (rows doubly stochastic):
#  (1) |A^T u|_2^2+|B^T u|_2^2 <= |u|_2^2 on mean-zero u ; (2) E_q(A^T u)+E_q(B^T u) <= E_q(u), E_q(u)=min_c |u-c|_q^q, q>=2
import numpy as np, math
from scipy.optimize import minimize_scalar, minimize
rng=np.random.default_rng(0)
def conv(a,b):
    n=len(a); A=np.poly(a); B=np.poly(b); f=[math.factorial(i) for i in range(n+1)]
    return np.array([sum(f[n-i]*f[n-(k-i)]/(f[n]*f[n-k])*A[i]*B[k-i] for i in range(k+1)) for k in range(n+1)])
def jac(a,b):
    n=len(a); C=conv(a,b); c=np.sort(np.roots(C).real); d=np.polyder(C); f=[math.factorial(i) for i in range(n+1)]
    J=np.zeros((n,n)); B=np.poly(b)
    for j in range(n):
        q=np.poly(np.delete(a,j)); dA=np.concatenate([[0],-q])   # d/da_j of poly
        D=np.array([sum(f[n-i]*f[n-(k-i)]/(f[n]*f[n-k])*dA[i]*B[k-i] for i in range(k+1)) for k in range(n+1)])
        J[:,j]=-np.polyval(D,c)/np.polyval(d,c)
    return J
def Eq(u,q):
    lo,hi=u.min(),u.max()
    for _ in range(60):
        m=(lo+hi)/2; g=(np.sign(u-m)*np.abs(u-m)**(q-1)).sum()
        if g>0: lo=m
        else: hi=m
    return (np.abs(u-(lo+hi)/2)**q).sum()
w1=9;mn=9;w2={}
for t in range(1500):
    n=int(rng.integers(3,7)); a=np.sort(rng.normal(0,1,n)); b=np.sort(rng.normal(0,rng.choice([.3,1,3]),n))
    if min(np.diff(a).min(),np.diff(b).min())<.05: continue
    A=jac(a,b);B=jac(b,a); mn=min(mn,A.min(),B.min())
    M=A@A.T+B@B.T; P=np.eye(n)-1/n; w1=min(w1,1-np.linalg.eigvalsh(P@M@P).max())
    for q in (2.2,3,5,12):
        fun=lambda u:1-(Eq(A.T@u,q)+Eq(B.T@u,q))/max(Eq(u,q),1e-300)
        v=min(fun(rng.normal(size=n)) for _ in range(6)); 
        if t%5==0: v=min(v,minimize(fun,rng.normal(size=n),method='Nelder-Mead',options=dict(maxfev=250)).fun)
        w2[q]=min(w2.get(q,9),v)
print('min entry',mn,'margin l2',w1,'margin E_q',w2)
