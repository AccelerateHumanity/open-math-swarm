import numpy as np, itertools, math, sys, time
from scipy.spatial import ConvexHull
from gen import analyze
def poly2(N,h,j):
    # slice x3=j: constraints N[:,:2] y <= h - N[:,2] j, y>=0
    A=np.vstack([N[:,:2],-np.eye(2)]); b=np.concatenate([h-N[:,2]*j,[0,0]])
    V=[]
    for a,c in itertools.combinations(range(len(A)),2):
        M=A[[a,c]]
        if abs(np.linalg.det(M))<1e-12: continue
        x=np.linalg.solve(M,b[[a,c]])
        if np.all(A@x<=b+1e-9): V.append(x)
    V=np.array(V)
    if len(V)<3: return 0,0,0
    try: ar=ConvexHull(V).volume
    except Exception: return 0,0,0
    m=V.max(0); return ar,max(m),min(m)
rng=np.random.default_rng(int(sys.argv[1])); t0=time.time(); worst=(9,)
while time.time()-t0<float(sys.argv[2]):
    k=rng.integers(1,5)
    # fully shifted normals: 0<=n1<=n2<=n3
    N=np.sort(rng.integers(0,5,size=(k,3)),axis=1).astype(float)
    N=N[N[:,2]>0]
    if len(N)==0: continue
    S=rng.uniform(3,15)
    h=np.array([S*n[2]*rng.uniform(0.6,1.6) for n in N])
    if rng.random()<0.5: h=np.round(h)
    r=analyze(N,h)
    if r is None or r[1]<=0.5: continue
    c,rhs,vol,inter=r
    a3=inter[2]; tot=0
    for j in range(1,int(math.ceil(a3))):
        ar,p,q=poly2(N,h,j)
        if q>=2: tot+=ar*(1-1/p)*(1-2/q)
    rat=tot/rhs
    if rat<worst[0]: worst=(rat,c/rhs,N.tolist(),h.tolist(),inter); print(worst,flush=True)
