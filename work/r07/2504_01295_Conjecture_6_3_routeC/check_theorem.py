"""1. scalar inequality D>=0 on a grid. 2. theorem for random signed weights with exact M (Hamming/Kneser/Johnson-type and random simplices).
3. for slack instances: sign of X^(p-1) on the support of locally optimal W, and value of the slack term."""
import os; os.environ["OPENBLAS_NUM_THREADS"]="1"
import numpy as np, itertools, time
from scipy.optimize import minimize
rng=np.random.default_rng(5)
def y(x,p,t): return np.where(x>0,t*(p-1+1/(t+1)),t**p/(t+1))*np.abs(x)**(p-1)
def f(x,p,t): return np.where(x>0,1,-t**(p-1))*np.abs(x)**p
worst=1e9
for t in (.3,1,1.2,2,3.7,10):
  for p in (2,2.1,2.7,3,4.5,9):
    g=np.r_[np.linspace(-1.5,1.5,601)*max(t,1),t,-1,-t]; a,b=np.meshgrid(g,g)
    v=y(a,p,t)*(b+a/t)+y(b,p,t)*(a+b/t)-f(a,p,t)-f(b,p,t); worst=min(worst,(v/(1+np.abs(f(a,p,t))+np.abs(f(b,p,t)))).min())
print("scalar min",worst)
def E(W,p):
    l=np.linalg.eigvalsh(W); return (np.maximum(l,0)**p).sum(),(np.maximum(-l,0)**p).sum()
w=-9e9
def test(U,v,rep=40):
    global w
    M=U@U.T; mask=np.abs(M+v)<1e-9; t=1/v
    if not mask.any(): return
    for _ in range(rep):
        W=rng.normal(size=M.shape)*rng.choice([0,1],size=M.shape,p=[.4,.6]); W=(W+W.T)*mask
        if rng.random()<.5: W=np.abs(W)
        if not W.any(): continue
        for p in (2,2.3,3,3.5,6):
            a,b=E(W,p); w=max(w,np.log(a/b)-(p-1)*np.log(t),np.log(b/a)-(p-1)*np.log(t))
for d in (3,4,5,6):
    U=np.array(list(itertools.product((-1,1),repeat=d)))/np.sqrt(d)
    for k in range(d//2+1,d+1): test(U,(2*k-d)/d,15)
for n,k in ((5,2),(6,2),(7,3),(6,3)):
    S=np.array([[i in c for i in range(n)] for c in itertools.combinations(range(n),k)])-k/n; U=S/np.linalg.norm(S,axis=1)[:,None]
    for v in np.unique(np.round(-(U@U.T)[(U@U.T)<-1e-6],12)): test(U,v)
print("exact case, max log excess (must be <=0):",w)
# slack instances
t0=time.time(); neg=0; tot=0; worstslack=-9; bestval={}
from collections import Counter
while time.time()-t0<300:
    d=int(rng.integers(2,6)); n=int(rng.integers(6,17)); U=rng.normal(size=(n,d)); U/=np.linalg.norm(U,axis=1)[:,None]
    M=U@U.T; v=rng.uniform(.15,.7); I,J=np.where(np.triu(M<=-v,1)); 
    if len(I)<4: continue
    t=1/min(-M[I,J]); p=float(rng.choice([2.2,2.5,2.8,3.5]))
    def F(s):
        W=np.zeros((n,n)); W[I,J]=s*s; W+=W.T; l,V=np.linalg.eigh(W); m=l[-1]+1e-300; a=np.maximum(l,0)/m; b=np.maximum(-l,0)/m
        G=(V*(a**(p-1)/(a**p).sum()+b**(p-1)/(b**p).sum()))@V.T/m
        return -np.log((a**p).sum()/(b**p).sum()),-4*p*G[I,J]*s
    r=minimize(F,rng.random(len(I))+.05,jac=True,method="L-BFGS-B",options=dict(maxiter=3000,ftol=1e-15,gtol=1e-10))
    W=np.zeros((n,n)); W[I,J]=r.x**2/ (r.x**2).max(); W+=W.T; l,V=np.linalg.eigh(W)
    X=(V*np.maximum(l,0)**(p-1))@V.T; Y=(V*np.maximum(-l,0)**(p-1))@V.T
    yA=t*(p-1+1/(t+1))*X+t**p/(t+1)*Y
    sup=W>1e-4; tot+=1; neg+=bool((X[sup]<-1e-6).any())
    slack=(yA*(M+1/t)*W).sum()/np.abs(yA*W).sum(); worstslack=max(worstslack,slack)
    bestval[p]=max(bestval.get(p,-9),-r.fun-(p-1)*np.log(t))
print("local maximisers",tot,"with negative X^(p-1) entry on support",neg,"max slack term (<=0 suffices)",worstslack,bestval)
