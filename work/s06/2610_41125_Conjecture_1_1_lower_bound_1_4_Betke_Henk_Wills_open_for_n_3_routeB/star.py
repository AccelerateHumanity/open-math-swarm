import numpy as np, math, sys
def gap(b):
    n=len(b); bn=b[-1]; S=0.0; j=1
    while True:
        u=1-j/bn
        if u<=0 or b[n-2]*u<n-1: break
        S+=np.prod([b[i]*u-(i+1) for i in range(n-1)]); j+=1
    T=np.prod([b[i]-(i+1) for i in range(n)])/n
    return S,T
rng=np.random.default_rng(int(sys.argv[2])); n=int(sys.argv[1]); worst=9
for it in range(int(sys.argv[3])):
    sc=rng.choice([0.5,2,6,20]); b=n+rng.random(n)*sc
    if rng.random()<0.5:
        m=rng.integers(n,n+15); b=m+rng.choice([-1,1,0],n)*rng.random(n)*rng.choice([1e-3,0.1,0.5])
    if rng.random()<0.3: b=np.where(rng.random(n)<0.5,np.round(b),b)
    b=np.sort(b)[::-1]
    if b[-1]<n: continue
    S,T=gap(b)
    if T<=1e-12: continue
    if S/T<worst: worst=S/T; print(worst,b.tolist(),flush=True)
