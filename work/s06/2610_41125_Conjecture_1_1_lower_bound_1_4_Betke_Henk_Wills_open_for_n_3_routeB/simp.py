import numpy as np, itertools, math
def cnt(p,q,r):
    c=0
    for z in range(1,int(math.ceil(r))):
        for y in range(1,int(math.ceil(q))):
            s=1-z/r-y/q
            if s<=0: break
            # x>=1, x< p*s
            c+=max(0,int(math.ceil(p*s))-1)
    return c
best=(9,None)
rng=np.random.default_rng(1)
for it in range(200000):
    r=3+rng.random()*rng.choice([1,3,10]); q=r+rng.random()*rng.choice([0.01,1,5,20]); p=q+rng.random()*rng.choice([0.01,1,5,40])
    rhs=p*q*r/6*(1-1/p)*(1-2/q)*(1-3/r)
    if rhs<1e-9: continue
    rat=cnt(p,q,r)/rhs
    if rat<best[0]: best=(rat,(p,q,r)); print(best,flush=True)
