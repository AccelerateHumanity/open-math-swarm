# ratio vol(P)vol((P-P)^o)(d!)^2/F(P) for 0/1 polytopes and random ones
import numpy as np, itertools, math, random, sys
from scipy.spatial import ConvexHull, HalfspaceIntersection
def ratio(V):
    V=np.array(V,float); d=V.shape[1]
    H=ConvexHull(V)
    facets=set()
    for q in H.equations:
        facets.add(frozenset(np.where(abs(V@q[:-1]+q[-1])<1e-9)[0]))
    # vertices
    def dim(S):
        S=list(S); return np.linalg.matrix_rank(V[S]-V[S[0]],tol=1e-8)
    from functools import lru_cache
    @lru_cache(None)
    def fl(F,k):
        if k<=1: return 2 if k==1 else 1
        s={F&G for G in facets if not F<=G}
        s={x for x in s if len(x)>=k and dim(x)==k-1}
        return sum(fl(x,k-1) for x in s)
    N=sum(fl(F,d-1) for F in facets)
    D=np.array([a-b for a in V for b in V])
    HD=ConvexHull(D)
    pol=-HD.equations[:,:-1]/HD.equations[:,-1:]
    pol=np.unique(pol.round(9),axis=0)
    vo=ConvexHull(pol).volume
    return H.volume*vo*math.factorial(d)**2/N, N, len(facets), len(H.vertices)
def lev2(V):
    V=np.array(V,float);H=ConvexHull(V)
    for q in H.equations:
        if len(np.unique((V@q[:-1]).round(7)))>2: return False
    return True
if __name__=="__main__":
    d=int(sys.argv[1]); cnt=int(sys.argv[2]); random.seed(1)
    cube=list(itertools.product([0,1],repeat=d)); seen={}
    for it in range(cnt):
        if d==3:
            if it>=256: break
            S=[c for i,c in enumerate(cube) if it>>i&1]
        else: S=random.sample(cube,random.randint(d+1,2**d))
        if len(S)<=d or np.linalg.matrix_rank(np.array(S)-np.array(S[0]))<d: continue
        r,N,f,v=ratio(S); key=(round(r,6),N,f,v,lev2(S))
        seen.setdefault(key,S)
    for k in sorted(seen,reverse=True)[:40]: print(k, seen[k] if d<5 and k[0]>.999 else '')
    print("nonequal max", max(k[0] for k in seen if k[0]<.99999), len(seen))
