# Twisted signed-Potts relaxation of the profile a=1 (covers all subdivided/thickened bipartite graphs).
# Vertices have a side; edge factor: across: t if c_v = s(c_u) else 1; within a side: 1 if c_v = s(c_u) else t ; t in [0,1]
import numpy as np, itertools, sys, time
from scipy.optimize import minimize
q=int(sys.argv[1]); n=int(sys.argv[2]); T=float(sys.argv[3]); cyc=int(sys.argv[4]); rng=np.random.default_rng(int(sys.argv[5]))
C=np.array(list(itertools.product(range(q),repeat=n-1)))
C=np.hstack([C,np.zeros((len(C),1),int)])  # last vertex is fixed only for the trivial cover
Cf=np.array(list(itertools.product(range(q),repeat=n)))
E=list(itertools.combinations(range(n),2))
perms=[np.array(p) for p in itertools.permutations(range(q))]
rot=[np.array([(i+k)%q for i in range(q)]) for k in range(q)]
def comp(p,r): return p[r]
def inv(p): r=np.empty_like(p); r[p]=np.arange(len(p)); return r
best=(1e9,);t0=time.time();it=0
while time.time()-t0<T:
    it+=1
    k=rng.integers(1,n//2+1); side=np.array([0]*k+[1]*(n-k)); rng.shuffle(side)
    G=rot if cyc else perms
    g={}
    for e in E: g[e]=G[rng.integers(len(G))] if e[0]!=0 else G[0]*0+np.arange(q)
    tri=[]
    for a,b,c in itertools.combinations(range(n),3):
        h=comp(inv(g[(a,c)]),comp(g[(b,c)],g[(a,b)]))
        if (h!=np.arange(q)).any(): tri.append((E.index((a,b)),E.index((b,c)),E.index((a,c)), (h!=np.arange(q)).sum()))
    if not tri: continue
    M=np.array([np.where((g[e][Cf[:,e[0]]]==Cf[:,e[1]])==(side[e[0]]!=side[e[1]]),1,0) for e in E],float) # 1 if penalized
    M0=np.array([np.where((Cf[:,e[0]]==Cf[:,e[1]])==(side[e[0]]!=side[e[1]]),1,0) for e in E],float)
    A=np.array([side[e[0]]!=side[e[1]] for e in E])
    def f(y,full=False):
        lt=-np.exp(y)   # log t
        wb=np.exp(lt@M); w0=np.exp(lt@M0); Zb=wb.sum(); Z0=w0.sum()
        d=1-Zb/Z0
        gd=-(M@wb)/Z0+Zb/Z0**2*(M0@w0)
        t=np.exp(lt)
        x=np.where(A,(1-t)/(t+q-1),(1-t)/(1+(q-1)*t))
        dx=np.where(A,-q/(t+q-1)**2,-q/(1+(q-1)*t)**2)
        D=0;gD=np.zeros(len(E))
        for i,j,l,m in tri:
            D+=m*x[i]*x[j]*x[l]; gD[i]+=m*x[j]*x[l]; gD[j]+=m*x[i]*x[l]; gD[l]+=m*x[i]*x[j]
        gD=gD*dx*t   # d/dlt
        r=d/D
        gr=(gd/D-d*gD/D**2)*lt
        return r,gr
    y=rng.normal(rng.uniform(-1.5,1.5),rng.uniform(.3,1.5),len(E))
    o=minimize(f,y,jac=True,method='L-BFGS-B',bounds=[(-5,3.5)]*len(E),options=dict(maxiter=150))
    if o.fun<best[0]-1e-6:
        best=(o.fun,side,np.round(np.exp(-np.exp(o.x)),4),{e:g[e].tolist() for e in E}); print(it,best[0],side.tolist(),flush=True)
        if o.fun<-1e-9: print("NEG",best,flush=True)
print(q,n,it,best)
