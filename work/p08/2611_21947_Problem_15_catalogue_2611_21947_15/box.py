# Q(K)=max det(u1,u2,u3) with all ±u1±u2±u3 in K. d_ctr(T,K)=3 => Q(K)Q(K°)>=1/27.
import numpy as np, sys
from scipy.optimize import minimize
sys.path.insert(0,sys.argv[1]); from vol import pol
rng=np.random.default_rng(2)
S=np.array([[1,1,1],[1,1,-1],[1,-1,1],[1,-1,-1]],float)
def Q(H,starts=60):
    f=lambda x:-np.linalg.det(x.reshape(3,3))
    def g(x):
        w=x.reshape(3,3); return -np.array([np.cross(w[1],w[2]),np.cross(w[2],w[0]),np.cross(w[0],w[1])]).ravel()
    A=np.array([np.kron(s,h) for s in S for h in H]); A=np.vstack([A,-A]); B=(0,None)
    for _ in range(starts):
        x=rng.normal(size=9); x/=np.abs(A@x).max()
        if f(x)>0:x=-x
        o=minimize(f,x,jac=g,constraints=[dict(type='ineq',fun=lambda x:1-A@x,jac=lambda x:-A)],method='SLSQP',options=dict(maxiter=300,ftol=1e-13))
        if (1-A@o.x).min()>-1e-7 and -o.fun>B[0]: B=(-o.fun,o.x.reshape(3,3))
    return B
def pr(n,p,st=60):
    p=np.array(p,float); a=Q(p,st); b=Q(pol(p),st); print(n,'27QQ=',27*a[0]*b[0],'Q(M°)',a[0],'Q(M)',b[0],flush=True); return a,b
I=np.eye(3)
pr('octa',I)
for t in (.6,1,1.5,2,2.5,3,5):
    r=pr('t%g'%t,np.vstack([I,[t]*3]))
    if t==2: print(r)
a=(1+5**.5)/2; pr('icosa',[[0,1,a],[0,1,-a],[1,a,0],[1,-a,0],[a,0,1],[a,0,-1]]); pr('dod',pol(np.array([[0,1,a],[0,1,-a],[1,a,0],[1,-a,0],[a,0,1],[a,0,-1]])))
pr('hex',[[1,0,0],[0,1,0],[1,1,0],[0,0,1]])
for k in (4,4,4,4,5,5,5,6,6,7,8,8,12): pr(k,rng.normal(size=(k,3)),30)
