# minimise spectral radius of |normalised Gram| (zero entries on non-edges) over p and a
import numpy as np,sys
from scipy.optimize import minimize
u=lambda i:i%5; v=lambda i:5+i%5; w=10
E=set()
for i in range(5):
    for e in [(v(i),v(i+1)),(u(i),v(i-1)),(u(i),v(i+1)),(u(i),w)]: E.add(tuple(sorted(e)))
adj=lambda x,y:(min(x,y),max(x,y)) in E
def setup(W):
    U=[x for x in range(11) if x not in W]
    nb=[[c for c in U if adj(x,c)] for x in W]
    ed=[(i,j) for i in range(7) for j in range(i) if adj(W[i],W[j])]
    return U,nb,ed
def rho(z,W,nb,ed):
    p=z[:11];a=z[11:]
    h=np.array([(p[W[i]]-p[nb[i][0]])**2-(a[i]-p[nb[i][0]])**2 if nb[i] else np.nan for i in range(7)])
    if (h<=1e-3).any(): return 50+np.sum(np.maximum(0,1e-3-h))
    N=np.zeros((7,7))
    for i,j in ed:
        g=(h[i]+h[j]-(p[W[i]]-p[W[j]])**2+(a[i]-a[j])**2)/2
        N[i,j]=N[j,i]=abs(g)/np.sqrt(h[i]*h[j])
    return np.linalg.eigvalsh(N)[-1]
if __name__=="__main__":
  rng=np.random.default_rng(int(sys.argv[1]))
  for W in [(0,1,3,5,6,7,9),(0,1,2,3,6,7,10)]:
    U,nb,ed=setup(W);print(W,U,nb,ed)
    if not all(nb): print("free vertex, skip");continue
    seeds=[[-3,-2,0,5,4,-1,-5,1,-4,3,2]]
    res=[]
    for t in range(60):
      p=np.array(seeds[0],float) if t%3==0 else rng.integers(-10,11,11).astype(float)
      a=np.array([p[c[0]] for c in nb])+rng.normal(size=7)*.3
      z=np.r_[p,a]
      for _ in range(4):
        r=minimize(rho,z,args=(W,nb,ed),method="Powell",options=dict(maxiter=60)); z=r.x
      res.append((r.fun,z)); 
    res.sort(key=lambda t:t[0])
    for f,z in res[:4]: print(f,z[:11].round(3).tolist(),z[11:].round(3).tolist())
