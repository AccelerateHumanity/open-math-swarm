import numpy as np
rng=np.random.default_rng(1)
def exc(N,n): # Vervaat via 3D Bessel bridge
    b=[]
    for _ in range(3):
        w=np.cumsum(rng.standard_normal((N,n)),1)/np.sqrt(n); t=np.arange(1,n+1)/n
        b.append(w-t*w[:,-1:])
    return np.sqrt(sum(x*x for x in b))
for n in(1000,4000,16000):
    r=[]
    for _ in range(100):
        N=200
        B=np.cumsum(rng.standard_normal((N,n)),1)/np.sqrt(n)
        r.append(np.maximum(0,(B/2+np.sqrt(2)/4*(exc(N,n)+exc(N,n))).max(1)))
    r=np.concatenate(r);print(n,r.mean(),r.std()/len(r)**.5,"corrected",r.mean()+0.5826*.5/np.sqrt(n)*1.41)
