# p_v in simplex, thr_i(+)=be_i, thr_i(-)=2-be_i ; reflecting chain on {v_j=eps} with rates p_{v,i}/thr_i(v_i);
# G_j^eps = E_stat p_{v,j}.  Minimise sum_j max(G_j^+,G_j^-) (soft max -> true value reported)
import numpy as np,sys,itertools
from scipy.optimize import minimize
n=int(sys.argv[1]);rng=np.random.default_rng(int(sys.argv[2]));bal=int(sys.argv[4])
V=np.array(list(itertools.product([1,-1],repeat=n)));idx={tuple(v):k for k,v in enumerate(V)}
fl=np.array([[idx[tuple(v*np.where(np.arange(n)==j,-1,1))] for j in range(n)] for v in V])
H=[(j,[k for k in range(2**n) if V[k,j]==e]) for j in range(n) for e in (1,-1)]
T=[]
for j,S in H:
    pos={s:k for k,s in enumerate(S)}
    T.append((j,np.array(S),[(np.arange(len(S)),i,np.array([pos[fl[s,i]] for s in S])) for i in range(n) if i!=j]))
def GH(x):
    y=x[:n*2**n].reshape(-1,n);P=np.exp(y-y.max(1)[:,None]);P/=P.sum(1)[:,None];P=P*(1-1e-9*n)+1e-9
    be=np.ones(n) if bal else 2/(1+np.exp(x[n*2**n:]))
    R=P/np.where(V==1,be,2-be);out=[]
    for j,S,mv in T:
        m=len(S);L=np.zeros((m,m))
        for a,i,b in mv: L[b,a]+=R[S,i];L[a,a]-=R[S,i]
        L[-1]=1;r=np.zeros(m);r[-1]=1
        out.append(np.linalg.solve(L,r)@P[S,j])
    return np.array(out).reshape(n,2),P,be
def f(x,p):
    g=GH(x)[0]
    return ((g**p).mean(1)**(1/p)).sum()+1e-9*(x**2).sum()
best=9;hist=[]
for t in range(int(sys.argv[3])):
    x=np.concatenate([rng.normal(size=n*2**n)*rng.choice([.5,1.5,4]),rng.normal(size=n)*rng.choice([.5,2])])
    try:
        for p in (4,20,100,600): x=minimize(f,x,args=(p,),method='L-BFGS-B',options=dict(maxiter=300)).x
    except np.linalg.LinAlgError: continue
    g,P,be=GH(x);v=g.max(1).sum();hist.append(v)
    if v<best: best=v;bx=x;print(t,v,flush=True)
g,P,be=GH(bx);print(np.round(g,5),be);print(np.c_[V,np.round(P,4)]);print(np.sort(hist)[:10])
