# (A) near-flat orthogonal matrices from a Hadamard matrix minus d rows/cols -> d_cen(T,P) bound (Problem 38)
# (B) dpi of cube/hexagon/disc-like pairs tends to 1 (Problems 43,44); (C) search for C with vr(P,C)>vr(P,T), n=3,4 (Problems 35,37)
import numpy as np, itertools, sys
from scipy.linalg import hadamard, polar
from scipy.spatial import ConvexHull
rng=np.random.default_rng(1)
def ratio(H,d):
    h=len(H);N=h-d
    # random row/col signs+perms away from first column
    P=H[rng.permutation(h)][:N]; c=np.r_[0,1+rng.permutation(h-1)][:N]; A=P[:,c]
    U,_=polar(A+1e-9*rng.normal(size=A.shape)); u=np.ones(N)/np.sqrt(N); c0=U[:,0]
    s=1+c0@u
    # rotation taking c0 to u
    R=np.eye(N)-np.outer(c0+u,c0+u)/s+2*np.outer(u,c0)
    V=R@U; assert abs(V[:,0]-u).max()<1e-8
    M=V*np.sqrt(N); mx=abs(M[:,1:]).max(); W=M[:,1:]/mx   # vertices in the cube, centroid 0
    n=N-1; lam=(abs(M[:,1:]).sum(1)*mx).max()              # barycentric coordinate i: (1+<W_i*mx^2,x>)/N
    return lam/n
for h in (64,256,1024):
    H=hadamard(h)
    print('h',h,[(d,round(ratio(H,d),4)) for d in (0,1,2,3,5,8)],flush=True)
# (B) cube [0,1]^n-type blow-up at a vertex: y = x/(eps+ (1-eps) sum x... ) ; polygon with m vertices
def blow(V,eps):  # V polygon containing vertex 0 with edges along the axes; region x,y>=0
    s=V.sum(1,keepdims=True); return V/(eps+s)
sq=np.array([[0,0],[1,0],[1,1],[0,1.]]); hx=np.array([[0,0],[1,0],[2,1],[2,2],[1,2],[0,1.]])
for e in (1e-1,1e-2,1e-3):
    print(e,[(round(float(max(1/min(blow(V,e)[:,0].max(),blow(V,e)[:,1].max()),1)),5)) for V in (sq,hx)])
# (C)
def f(pts,n,starts=40):
    try: C=ConvexHull(pts)
    except Exception: return 0
    D=(pts[:,None]-pts[None]).reshape(-1,n); 
    try: Q=ConvexHull(D)
    except Exception: return 0
    U=np.unique(np.round(-Q.equations[:,:n]/Q.equations[:,n:],9),axis=0)
    best=0
    for _ in range(starts):
        X=U[rng.integers(len(U),size=n)].copy();old=-1
        for it in range(30):
            for i in range(n):
                cof=np.array([(-1)**(i+j)*np.linalg.det(np.delete(np.delete(X,i,0),j,1)) for j in range(n)])
                v=U@cof; X[i]=U[np.argmax(abs(v))]; val=abs(v).max()
            if val<=old+1e-12: break
            old=val
        best=max(best,val)
    return 1/(C.volume*best)
for n in (3,4):
    S=np.vstack([np.zeros(n),np.eye(n)]); print('simplex',n,f(S,n))
    top=0
    for m in range(n+1,n+5):
        for rep in range(6 if n==3 else 4):
            p=rng.normal(size=(m,n)); v=f(p,n,8); sig=.4
            for it in range(700 if n==3 else 250):
                q=p+sig*rng.normal(size=p.shape)*(rng.random((m,1))<.4); w=f(q,n,8)
                if w>v: p,v=q,w
                else: sig=max(sig*.99,.003)
            v=f(p,n,60); top=max(top,v)
        print(n,m,'best so far',round(top,4),flush=True)
