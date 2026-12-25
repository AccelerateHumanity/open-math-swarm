# checks phi_{mP} = U_m(phi_P * N_m) in R(Z/2), m odd: numeric verification on random swap-type involutions
import random, itertools
import numpy as np
from sympy import symbols
from scipy.spatial import ConvexHull
def series(ts,p,q):  # multiply by (1-t)^p (1+t)^q
    a=list(ts)
    for s in [-1]*p+[1]*q: a=[a[i]+(s*a[i-1] if i else 0) for i in range(len(a))]
    return a
def counts(V,sig,M):
    eq=ConvexHull(V).equations; tot=[1];fx=[1]
    V=np.array(V); 
    for k in range(1,M+1):
        rng=[range(k*V[:,i].min(),k*V[:,i].max()+1) for i in range(V.shape[1])]
        P=np.array(list(itertools.product(*rng)))
        P=P[(P@eq[:,:-1].T+k*eq[:,-1]<=1e-7).all(1)]
        tot.append(len(P)); fx.append(int((P==P@sig.T).all(1).sum()))
    return tot,fx
random.seed(1); bad=0;n=0
for name,sig,p,q in [('swap',np.array([[0,1,0],[1,0,0],[0,0,1]]),2,1),('neg1',np.diag([-1,-1,1]),1,2)]:
    for _ in range(12):
        V=[]
        for _ in range(random.randint(2,3)):
            v=np.array([random.randint(-1,1) for _ in range(3)]); V+=[list(v),list(sig@v)]
        V=[list(x) for x in {tuple(v) for v in V}]
        try: tot,fx=counts(V,sig,12)
        except Exception: continue
        m=3; K=12//m
        h=series(tot,4,0); g=series(fx,p+1,q)
        h3=series(tot[::m],4,0); g3=series(fx[::m],p+1,q)
        def mul(a,b): return [sum(a[i]*b[j-i] for i in range(j+1) if j-i<len(b)) for j in range(len(a))]
        N1=[1];N2=[1]
        for _ in range(4): N1=list(np.convolve(N1,[1]*m))
        for _ in range(p+1): N2=list(np.convolve(N2,[1]*m))
        for _ in range(q): N2=list(np.convolve(N2,[(-1)**j for j in range(m)]))
        a=mul(h,N1)[::m]; b=mul(g,N2)[::m]
        n+=1; ok=(a==h3 and b==g3)
        eff=all(x>=abs(y) for x,y in zip(h,g)); eff3=all(x>=abs(y) for x,y in zip(h3,g3))
        print(name,ok,eff,eff3)
        bad+= (not ok) or (eff and not eff3)
print('tested',n,'bad',bad)
