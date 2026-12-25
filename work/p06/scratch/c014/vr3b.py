import numpy as np, sys, time, itertools
from fractions import Fraction as F
from vr3 import f
rng=np.random.default_rng(int(sys.argv[1])); t=time.time(); res=[]
def climb(p,sig,its,mn):
    v=f(p)[0]
    for it in range(its):
        q=p+sig*rng.normal(size=p.shape)*(rng.random((len(p),1))<.4); w=f(q)[0]
        if w>v: p,v=q,w; sig*=1.1
        else: sig=max(sig*.985,mn)
    return p,v
while time.time()-t<float(sys.argv[2]):
    p,v=climb(rng.normal(size=(int(rng.integers(6,10)),3)),.4,1000,1e-3)
    if v>3.02: res.append((v,p))
res.sort(key=lambda a:-a[0]); print(len(res),[round(v,4) for v,_ in res[:12]],flush=True)
from scipy.spatial import ConvexHull
for v,p in res[:3]:
    for s in (3e-2,3e-3,3e-4,3e-5,3e-6): p,v=climb(p,s,2500,s*1e-3)
    w=p[ConvexHull(p).vertices]; A=np.linalg.inv(w[1:4]-w[0]); w=(w-w[0])@A
    print(round(v,7),'verts',len(w)); print(np.round(w,4)); best=(v,w) 
    # exact check: every candidate normal from facets of D = C-C, brute force in rationals
    P=[tuple(F(round(x*100),100) for x in r) for r in w]
    def sub(a,b): return tuple(x-y for x,y in zip(a,b))
    def cr(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
    def dot(a,b): return sum(x*y for x,y in zip(a,b))
    E=[sub(a,b) for a,b in itertools.combinations(P,2)]
    # facet normals of C-C are cross products of two edge directions of C (vertex differences): superset of all candidates
    U=set()
    for a,b in itertools.combinations(E,2):
        n=cr(a,b)
        if any(n):
            h=[dot(n,x) for x in P]; wd=max(h)-min(h); n=tuple(x/wd for x in n)
            U.add(max(n,tuple(-x for x in n)))
    U=list(U); md=F(0)
    for a,b in itertools.combinations(U,2):
        c=cr(a,b); md=max(md,max(abs(dot(c,u)) for u in U))
    vol=F(0); c0=tuple(sum(x[i] for x in P)/len(P) for i in range(3))
    for a,b,c in itertools.combinations(P,3):
        n=cr(sub(b,a),sub(c,a)); s=[dot(n,sub(x,a)) for x in P]; 
        if all(x<=0 for x in s) or all(x>=0 for x in s): vol+=abs(dot(n,sub(c0,a)))/6   # simplicial (generic) only
    print('EXACT',[[str(x) for x in r] for r in P],'cands',len(U),'vol',vol,'maxdet',md,'ratio',1/(vol*md),float(1/(vol*md)),flush=True)
