# distance-weighted graphs in H(n,q) and J(n,k): exact chi_v by LP, maximise p-energy ratio over weights
import numpy as np
from math import comb
from scipy.optimize import linprog, minimize
def ham(n,q):
    P=np.array([[sum((-1)**j*(q-1)**(i-j)*comb(k,j)*comb(n-k,i-j) for j in range(i+1)) for i in range(n+1)] for k in range(n+1)],float)
    return P,np.array([comb(n,k)*(q-1)**k for k in range(n+1)],float)
def joh(n,k):
    P=np.array([[sum((-1)**j*comb(l,j)*comb(k-l,i-j)*comb(n-k-l,i-j) for j in range(i+1)) for i in range(k+1)] for l in range(k+1)],float)
    return P,np.array([comb(n,l)-(comb(n,l-1) if l else 0) for l in range(k+1)],float)
def chiv(P,m,S,eq=False):
    # kernel K_i=sum_l f_l P[l,i]/v_i, f>=0, sum f=1; K_i<=-s on S
    v=P[0]; k=len(m); Q=P/v
    A=np.c_[Q[:,S].T,np.ones(len(S))]; c=np.zeros(k+1); c[-1]=-1
    kw=dict(A_eq=np.r_[A,[[1]*k+[0]]],b_eq=np.r_[np.zeros(len(S)),1]) if eq else dict(A_ub=A,b_ub=np.zeros(len(S)),A_eq=[[1]*k+[0]],b_eq=[1])
    r=linprog(c,bounds=[(0,None)]*k+[(None,None)],**kw); return 1-1/r.fun
rng=np.random.default_rng(1); out=[]
sch=[(f'H({n},{q})',*ham(n,q)) for q in(2,3,4) for n in range(2,13 if q==2 else 7)]+[(f'J({n},{k})',*joh(n,k)) for k in range(2,7) for n in range(2*k,2*k+7)]
for name,P,m in sch:
    d=len(m)-1; PV=P/P[0]
    for mask in range(1,2**d):
        S=[i+1 for i in range(d) if mask>>i&1]
        if len(S)>5: continue
        c=chiv(P,m,S); 
        if c<2+1e-7: continue
        for p in(2,2.2,2.5,3,3.5,4,5,7,10,20):
          for sg in(1,-1):
            def f(z):
                w=np.exp(z-z.max()); l=PV[:,S]@w/w.sum()
                a=(m*np.maximum(l,0)**p).sum(); b=(m*np.maximum(-l,0)**p).sum()
                return -sg*np.log(a/b)/(p-1)+np.log(c-1)
            best=min((minimize(f,rng.normal(size=len(S))*s,method='Nelder-Mead',options=dict(maxiter=400)) for s in((0,1,3,3) if len(S)>1 else (0,))),key=lambda r:r.fun)
            out.append((best.fun,name,S,round(c,5),round(chiv(P,m,S,True),5),p,sg,np.round(best.x-best.x.max(),2)))
out.sort(key=lambda t:t[0]); print(len(out))
for o in out[:25]: print(*o)
print('noninteger or gap')
for o in [o for o in out if o[4]>o[3]+1e-4 or abs(o[3]-round(o[3]))>1e-3][:60]: print(*o)
