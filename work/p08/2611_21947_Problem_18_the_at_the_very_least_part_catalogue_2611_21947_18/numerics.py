"""Numerical upper estimates (not proofs) of d^cen(C,T), n=3, C symmetric, through
d^cen(C,T) = min_A max_{u in C}|Au|_1 * max_{s in {+-1}^3} ||A^{-1}s||_C ."""
import numpy as np, itertools
from scipy.optimize import minimize
S=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1.]])
rng=np.random.default_rng(1)
P=np.array([[1,0,0],[0,1,0],[0,0,1],[2,2,2.]])
Q=np.array([p for p in itertools.permutations([1,-1,.5])])
def poly(a):
    A=a.reshape(3,3)
    return np.abs(P@A.T).sum(1).max()*np.abs(Q@np.linalg.solve(A,S.T)).max()
def quart(c):
    L=np.array([[1,0,0],[0,1,0],[0,0,1],[1,1,1.]]); c=np.array(c,float)
    def dual(g):   # max g.x s.t. sum c (Lx)^4<=1, by Newton on F(x)/4-g.x
        x=np.linalg.solve(L.T@(c[:,None]*L),g)
        x=x*(g@x/ (c@(L@x)**4))**(1/3)
        for _ in range(60):
            y=L@x; gr=L.T@(c*y**3)-g; H=L.T@((3*c*y**2)[:,None]*L)+1e-13*np.eye(3)
            d=np.linalg.solve(H,gr); f0=c@y**4/4-g@x; t=1.
            while t>1e-9 and c@(L@(x-t*d))**4/4-g@(x-t*d)>f0+1e-15: t/=2
            x=x-t*d
            if np.abs(gr).max()<1e-12: break
        return g@x/(c@(L@x)**4)**.25
    def f(a):
        A=a.reshape(3,3)
        if abs(np.linalg.det(A))<1e-6: return 1e3
        return max(dual(s@A) for s in S)*((((L@np.linalg.solve(A,S.T))**4*c[:,None]).sum(0)).max())**.25
    return f
def best(f,k):
    b=9
    for _ in range(k):
        r=minimize(f,rng.normal(size=9),method='Nelder-Mead',options=dict(maxiter=6000,maxfev=6000,xatol=1e-10,fatol=1e-11,adaptive=True))
        r=minimize(f,r.x,method='Nelder-Mead',options=dict(maxiter=6000,maxfev=6000,xatol=1e-11,fatol=1e-12))
        b=min(b,r.fun)
    return b
print('polytope conv(+-e_i,+-(2,2,2))',best(poly,60),flush=True)
for c in ([1,1,1,1],[1,2,3,4],[1,1,1,1/16],[1,4,16,64]): print('quartic',c,best(quart(c),6),flush=True)
