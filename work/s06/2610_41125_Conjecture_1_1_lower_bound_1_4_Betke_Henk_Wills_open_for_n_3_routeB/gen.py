import numpy as np, itertools, math, sys
from scipy.spatial import ConvexHull
# body: {x>=0, N x <= h}, N rows nonneg
def analyze(N,h):
    N=np.asarray(N,float); h=np.asarray(h,float)
    A=np.vstack([N,-np.eye(3)]); b=np.concatenate([h,np.zeros(3)])
    V=[]
    for i,j,k in itertools.combinations(range(len(A)),3):
        M=A[[i,j,k]]
        if abs(np.linalg.det(M))<1e-12: continue
        x=np.linalg.solve(M,b[[i,j,k]])
        if np.all(A@x<=b+1e-9): V.append(x)
    V=np.array(V)
    try: vol=ConvexHull(V).volume
    except Exception: return None
    inter=sorted(V.max(axis=0),reverse=True)  # intercepts = max x_i (anti-blocking)
    if inter[2]<3: return None
    rhs=vol*(1-1/inter[0])*(1-2/inter[1])*(1-3/inter[2])
    mx=[int(math.ceil(t)) for t in V.max(axis=0)]
    g=np.mgrid[1:mx[0],1:mx[1],1:mx[2]].reshape(3,-1).T.astype(float)
    if len(g)==0: c=0
    else: c=int(np.sum(np.all(g@N.T<h-1e-9,axis=1)))
    return c,rhs,vol,inter
if __name__=="__main__":
    print(analyze([[1,1,1]],[10]))
    print(analyze([[1,1,1],[0,0,1]],[10,4]))
