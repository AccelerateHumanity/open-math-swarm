import numpy as np, math
rng=np.random.default_rng(3); worst=9
for it in range(400000):
    r=3+rng.random()*rng.choice([1,3,10,30]); q=r+rng.random()*rng.choice([0.01,1,5,20]); p=q+rng.random()*rng.choice([0.01,1,5,40])
    if rng.random()<0.3: r=round(r) if round(r)>=3 else r
    if rng.random()<0.3: q=max(r,round(q))
    if rng.random()<0.3: p=max(q,round(p))
    p,q,r=sorted([p,q,r],reverse=True)
    if r<3: continue
    tgt=(p-1)*(q-2)*(r-3)/6
    if tgt<=1e-12: continue
    S=0
    for j in range(1,int(math.ceil(r))):
        u=1-j/r
        if q*u>=2: S+=(q*u-2)*(p*u-1)/2
    if S/tgt<worst: worst=S/tgt; print(worst,p,q,r,flush=True)
