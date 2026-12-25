# For a maximal-volume simplex T and points y_i in C with L_i(y_i)=-m_i:
# d(C,T) <= F = min(1+sum m_i, n/rho), rho = largest copy of -T in conv(T u Y).
# Maximise F over Y (volume constraints on/off) to see what this method can give.
import numpy as np, sys, itertools
from scipy.optimize import linprog
n=int(sys.argv[1]); vol=int(sys.argv[2]); seed=int(sys.argv[3]); N=n+1
rng=np.random.default_rng(seed)
def rho(Y):
    nv=N+1+N*N; A=[];b=[]
    for k in range(N):
        for j in range(N):
            r=np.zeros(nv); r[j]=-1
            if j==k: r[N]=1
            r[N+1+k*N:N+1+k*N+N]=Y[:,j]
            A.append(r);b.append(0)
    e=np.zeros(nv);e[:N]=1;e[N]=-1
    c=np.zeros(nv);c[N]=-1
    R=linprog(c,A_ub=np.array(A),b_ub=b,A_eq=[e],b_eq=[1],bounds=[(None,None)]*N+[(0,None)]*(1+N*N),method='highs')
    return R.x[N]
def feas(Y):
    if np.abs(Y).max()>1+1e-9: return False
    if vol:
        for k in range(2,(vol if vol>1 else N)+1):
            for I in itertools.combinations(range(N),k):
                for J in itertools.combinations(range(N),k):
                    if abs(np.linalg.det(Y[np.ix_(I,J)]))>1+1e-9: return False
    return True
def F(Y): 
    S=np.maximum(-Y.min(0),0).sum()   # m_j = max over all known points
    return min(1+S,n/rho(Y))
def start():
    while 1:
        Y=np.zeros((N,N))
        for i in range(N):
            q=rng.dirichlet(np.ones(n)); m=rng.uniform(0,1)
            o=[j for j in range(N) if j!=i]; Y[i,i]=-m; Y[i,o]=(1+m)*q
        if feas(Y): return Y
best=0
for t in range(int(sys.argv[4])):
    Y=start(); f=F(Y); s=.3
    while s>1e-4:
        ok=0
        for _ in range(60):
            Z=Y.copy()
            for i in ([rng.integers(N)] if rng.random()<.6 else range(N)):
                d=rng.normal(size=N)*(rng.random(N)<.6); d[rng.integers(N)]-=d.sum(); Z[i]+=s*d
            Z=np.clip(Z,-1,1)
            j=rng.integers(N); Z[:,j]+=1-Z.sum(1)
            if not feas(Z): continue
            g=F(Z)
            if g>f+1e-12: ok+=1; Y,f=Z,g
        if ok<3: s*=.6
    if f>best+1e-6: best=f; print(t,f,rho(Y)); print(np.round(Y,4),flush=True)
