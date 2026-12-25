# polar form: z_v=v*lam_v ; G_i from reflecting chain on the half v_i=+ ; minimise sum HM(G_i,H_i)
import numpy as np,sys,itertools
from scipy.optimize import minimize
n=int(sys.argv[1]);rng=np.random.default_rng(int(sys.argv[2]))
V=np.array(list(itertools.product([1,-1],repeat=n)));idx={tuple(v):k for k,v in enumerate(V)}
fl=np.array([[idx[tuple(v*np.where(np.arange(n)==j,-1,1))] for j in range(n)] for v in V])
def stat(S,R): # stationary
    m=len(S);pos={s:k for k,s in enumerate(S)};L=np.zeros((m,m))
    for s in S:
        for j in range(n):
            t=fl[s,j]
            if t in pos: L[pos[t],pos[s]]+=R[s,j];L[pos[s],pos[s]]-=R[s,j]
    L[-1]=1;b=np.zeros(m);b[-1]=1
    return np.linalg.solve(L,b)
halves=[([k for k in range(2**n) if V[k,i]==1],[k for k in range(2**n) if V[k,i]==-1]) for i in range(n)]
def f(x,full=False):
    R=np.exp(x.reshape(-1,n)-x.reshape(-1,n).max(1)[:,None]);R/=R.sum(1)[:,None];R=R*(1-1e-7*n)+1e-7
    s=0;out=[]
    for i in range(n):
        g=stat(halves[i][0],R)@R[halves[i][0],i];h=stat(halves[i][1],R)@R[halves[i][1],i]
        out.append((g,h));s+=2*g*h/(g+h)
    if full:
        return s,out,R,2*0.5
    return s
best=9
for T in range(int(sys.argv[3])):
    x=rng.normal(size=2**n*n)*rng.choice([.5,1.5,4])
    r=minimize(f,x,method='L-BFGS-B',options=dict(maxiter=400))
    if r.fun<best: best=r.fun;bx=r.x;print(T,f(x),best,flush=True)
s,o,R,_=f(bx,True);print(np.round(o,4));print(np.c_[V,np.round(R,4)])
