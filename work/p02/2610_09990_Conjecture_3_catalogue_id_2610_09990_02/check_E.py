# spot-check (E) <=> ratio 1 on random 0/1 polytopes, and C via LP
import sys,itertools,random; sys.path.insert(0,sys.argv[1])
import numpy as np, classify as c
from scipy.spatial import ConvexHull
def data(V):
    eq=ConvexHull(V).equations; val=-(eq[:,:-1]@V.T+eq[:,-1:]); val/=val.max(axis=1)[:,None]
    return val[np.unique(np.round(val,6),axis=0,return_index=True)[1]]
def E(V):
    # (P-P) n lin(F) = F-F tested through support functions of vertices of section: all pairs LP
    from scipy.optimize import linprog
    val=data(V); d=V.shape[1]
    for row in val:
        F=V[np.abs(row)<1e-7]; X=c.reduce(F)
        diff=np.unique(np.round([a-b for a in X for b in X],7),axis=0)
        q=ConvexHull(diff).equations if X.shape[1]>1 else None
        L=(q[:,:-1]/-q[:,-1:]) if q is not None else np.array([[1/diff.max()]])
        for f in np.unique(np.round(L,7),axis=0):
            g=X@f; lo=g.min()
            A=np.c_[V,np.ones(len(V))]
            H=np.c_[F,np.ones(len(F))]; I=[]
            for i in range(len(F)):
                if np.linalg.matrix_rank(H[I+[i]])>len(I): I.append(i)
            r=linprog(np.zeros(d+1),A_eq=H[I],b_eq=(g-lo)[I],A_ub=np.r_[A,-A],b_ub=np.r_[np.ones(len(V))+1e-6,np.zeros(len(V))+1e-6],bounds=[(None,None)]*(d+1))
            if r.status!=0: return False
    return True
def ratio(V):
    import math
    S=(np.abs(data(V))>1e-7).astype(int); d=V.shape[1]
    diff=np.unique(np.round([a-b for a in V for b in V],9),axis=0); eq=ConvexHull(diff).equations
    pol=np.unique(np.round(eq[:,:-1]/-eq[:,-1:],9),axis=0)
    return ConvexHull(V).volume*ConvexHull(pol).volume*math.factorial(d)**2/c.flags(S)
random.seed(1); cnt={}
for d,N in((3,400),(4,300)):
    cube=list(itertools.product((0,1),repeat=d))
    for _ in range(N):
        V=np.array(random.sample(cube,random.randint(d+1,2**d)),float)
        if np.linalg.matrix_rank(V[1:]-V[0])<d: continue
        e=E(V); q=abs(ratio(V)-1)<1e-6; two=c.slack(V) is not None
        cnt[d,e,q,two]=cnt.get((d,e,q,two),0)+1
print('(d,E on facets,equality,2-level):count',cnt)
