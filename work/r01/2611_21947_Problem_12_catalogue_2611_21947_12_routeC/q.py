# search: A (N x N), diag -1, column sums 1, all minors in [-1,1], A^2 >= -1 entrywise (first-order optimality)?
import numpy as np, itertools, sys
from scipy.optimize import minimize
N=int(sys.argv[1]); trials=int(sys.argv[2]); seed=int(sys.argv[3])
rng=np.random.default_rng(seed)
lev=[]; idx={((),()):0}
prev={((),()):0}
for k in range(1,N+1):
    S=list(itertools.combinations(range(N),k)); cur={}; r=[];c=[];sub=[];sg=[]
    for R in S:
        for K in S:
            cur[(R,K)]=len(cur)
            r.append([R[0]]*k); c.append(list(K)); sub.append([prev[(R[1:],K[:j]+K[j+1:])] for j in range(k)]); sg.append([(-1)**j for j in range(k)])
    lev.append(tuple(np.array(z) for z in (r,c,sub,sg))); prev=cur
off=[(i,j) for i in range(N) for j in range(N) if i!=j]
def f(x):
    A=-np.eye(N); 
    A[oi,oj]=x
    M=[np.ones(1)]
    for r,c,sub,sg in lev: M.append((A[r,c]*M[-1][sub]*sg).sum(1))
    G=np.zeros((N,N)); val=0; g=np.zeros_like(M[-1])
    for k in range(N,0,-1):
        r,c,sub,sg=lev[k-1]
        e=np.maximum(np.abs(M[k])-1,0)*np.sign(M[k]); val+=(e**2).sum(); g=g+2*e
        np.add.at(G,(r,c),g[:,None]*M[k-1][sub]*sg)
        gn=np.zeros_like(M[k-1]); np.add.at(gn,sub,g[:,None]*A[r,c]*sg); g=gn
    e=A.sum(0)-1; val+=(e**2).sum(); G+=2*e
    B=A@A; e=np.maximum(-1-B,0); val+=(e**2).sum()
    G+=-2*(e@A.T+A.T@e)
    return val,G[oi,oj]
oi=np.array([o[0] for o in off]);oj=np.array([o[1] for o in off])
best=[]
for t in range(trials):
    x=rng.uniform(-1,1,len(off)) if t%2 else rng.choice([-1,0,1],len(off),p=[.15,.45,.4])+rng.normal(0,.1,len(off))
    R=minimize(f,x,jac=True,method='L-BFGS-B',bounds=[(-1,1)]*len(off),options=dict(maxiter=2000,ftol=1e-15,gtol=1e-10))
    best.append(R.fun)
    if R.fun<=min(best): 
        A=-np.eye(N);A[oi,oj]=R.x;b=A
print(N,sorted(best)[:6]); print(b.round(4)); print((b@b).round(3))
