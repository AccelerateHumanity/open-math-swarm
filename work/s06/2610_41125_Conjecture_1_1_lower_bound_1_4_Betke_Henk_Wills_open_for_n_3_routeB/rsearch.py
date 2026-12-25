import numpy as np, sys
from gen import analyze
seed=int(sys.argv[1]); rng=np.random.default_rng(seed)
best=[]
import time; t0=time.time()
while time.time()-t0<float(sys.argv[2]):
    k=rng.integers(1,5)
    N=rng.integers(0,int(sys.argv[3])+1,size=(k,3))
    N=N[N.sum(1)>0]
    if len(N)==0: continue
    # choose rhs so intercept along coordinate around scale
    S=rng.uniform(3,18)
    h=np.array([max(1,round(S*n.max()*rng.uniform(0.6,1.4))) if rng.random()<0.7 else S*n.max()*rng.uniform(0.6,1.4) for n in N])
    r=analyze(N,h)
    if r is None or r[1]<=0.5: continue
    rat=r[0]/r[1]
    best.append((rat,N.tolist(),h.tolist(),r))
    if rat<1.0+1e-9: print("VIOL?",rat,N.tolist(),h.tolist(),r,flush=True)
best.sort(key=lambda t:t[0])
for b in best[:15]: print(b)
