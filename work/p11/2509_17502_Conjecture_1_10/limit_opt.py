# Limit problem for odd k=2l+1: n hubs, weight w_S>=0 on nonempty S subset [n], sum |S| w_S = 1.
# value = sum over hub paths (s1..sl)/reversal of prod_{j=0..l} w{S : S cap {s1..sl} = {s_j,s_{j+1}} cap hubs}
# (hubs are mutually non-adjacent; joining two hubs only destroys paths). Projected by normalisation, L-BFGS from random starts.
import numpy as np, itertools, sys
from scipy.optimize import minimize
def run(l,n,trials,seed=0):
    rng=np.random.default_rng(seed); N=2**n-1
    size=np.array([bin(s).count('1') for s in range(1,N+1)],float)
    P=[p for p in itertools.permutations(range(n),l) if p[0]<p[-1]]
    M=np.zeros((len(P),l+1,N))
    for a,p in enumerate(P):
        full=sum(1<<x for x in p)
        t=[1<<p[0]]+[(1<<p[j])|(1<<p[j+1]) for j in range(l-1)]+[1<<p[-1]]
        for j in range(l+1):
            for s in range(1,N+1):
                if s&full==t[j]: M[a,j,s-1]=1
    def f(z):
        u=z*z; T=(size*u).sum(); w=u/T
        F=M@w; pr=F.prod(1); v=pr.sum()
        G=np.zeros(N)
        for j in range(l+1): G+=(np.delete(F,j,1).prod(1))@M[:,j,:]
        gu=(G-size*(G@w))/T
        c=4**0*(2*l+2)**(l+1)/4
        return -v*c, -gu*2*z*c
    best=(0,None)
    for _ in range(trials):
        z=rng.random(N)*(rng.random(N)<rng.choice([.3,.6,1]))+1e-3
        r=minimize(f,z,jac=True,method='L-BFGS-B',options=dict(maxiter=5000,ftol=1e-15,gtol=1e-10))
        if -r.fun>best[0]+1e-9:
            w=r.x**2; w/=(size*w).sum(); best=(-r.fun,w)
    v,w=best
    print(f"k={2*l+1} hubs={n} value/conjectured={v:.8f}",{bin(i+1)[2:].zfill(n):round(float(x),5) for i,x in enumerate(w) if x>1e-5},flush=True)
for l,ns in ((2,(2,3,4,5)),(3,(3,4,5,6)),(4,(4,5,6)),(5,(5,6,7))):
    for n in ns: run(l,n,60 if n<6 else 15)
