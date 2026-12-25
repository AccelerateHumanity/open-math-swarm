import numpy as np,itertools,time
V=list(itertools.product(range(3),repeat=3));idx={v:i for i,v in enumerate(V)}
E=[(idx[u],idx[v]) for u in V for v in V if u<v and sum(a!=b for a,b in zip(u,v))==1]
P=[(e,f) for e,f in itertools.combinations(E,2) if len({*e,*f})==4]
a=np.array([p[0][0] for p in P]);b=np.array([p[0][1] for p in P]);c=np.array([p[1][0] for p in P]);d=np.array([p[1][1] for p in P])
Va=np.array(V);w=np.exp(2j*np.pi*np.arange(3)/3)/np.sqrt(3)
def cnt(T): # T: (k,3)
    pos=sum(np.exp(1j*T[:,i])[:,None]*w[Va[:,i]][None,:] for i in range(3))
    A,B,C,D=pos[:,a],pos[:,b],pos[:,c],pos[:,d]
    cr=lambda p,q,r:((q-p).conj()*(r-p)).imag
    s1=cr(A,B,C)*cr(A,B,D);s2=cr(C,D,A)*cr(C,D,B)
    eps=np.minimum(abs(s1),abs(s2)).min(axis=1)
    return ((s1<0)&(s2<0)).sum(1),eps
from collections import Counter
rng=np.random.default_rng(1);H=Counter();best=(999,)
t=time.time();n=0
while time.time()-t<90:
    T=np.zeros((400,3));T[:,1:]=rng.random((400,2))*2*np.pi/3
    k,e=cnt(T);n+=400;H.update(k.tolist());i=k.argmin()
    if k[i]<best[0]:best=(int(k[i]),np.degrees(T[i]),e[i])
print(n,sorted(H.items()),best)
