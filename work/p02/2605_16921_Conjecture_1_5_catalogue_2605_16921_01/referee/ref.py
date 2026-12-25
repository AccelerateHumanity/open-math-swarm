# Independent referee check, d=2, exact rationals. Lattice: random row-reduced Hecke-type sublattices
# p^{-1/3}-scaling is irrational, so work in coordinates where the scale is absorbed in the slab bounds.
# Hecke points {(v) in Z^3 : v.(a,b,1)=0 mod p} equidistribute to Haar for large p (scale p^(1/3)).
import random, math
import numpy as np
random.seed(7); p=1000003; s=p**(1/3)
def lll(B):
    B=[list(map(int,b)) for b in B]
    ch=True
    while ch:   # pairwise/greedy reduction, good enough in dim 3
        ch=False
        B.sort(key=lambda b:sum(x*x for x in b))
        for i in (1,2):
            for c in range(-2,3):
                for e in range(-2,3):
                    pass
            for j in range(i):
                q=round(sum(x*y for x,y in zip(B[i],B[j]))/sum(x*x for x in B[j]))
                if q: B[i]=[x-q*y for x,y in zip(B[i],B[j])]; ch=True
    return np.array(B)
R=1.0; cnt=[]; noncol=0; big=0; pair=[]
T=6000
g=np.array([[2.,3.],[1.,2.]]); shift=np.array([5.,-3.]); cg=[]
for _ in range(T):
    a,b=random.randrange(p),random.randrange(p)
    B=lll([[1,0,-a],[0,1,-b],[0,0,p]])
    inv=np.linalg.inv(B/s)
    # points with |x/h|_inf<=R , 1<=h<=3 : |x|<=3R; box radius r
    def cloud(M):   # apply M in SL3 to lattice, return integer vectors in unit cone
        L=(B/s)@M.T; Li=np.linalg.inv(L); r=np.array([3*R,3*R,3])
        bd=np.ceil(np.abs(Li).T@r).astype(int)
        if np.prod(2*bd+1.0)>3e6: return None
        G=np.stack(np.meshgrid(*[np.arange(-k,k+1) for k in bd],indexing='ij'),-1).reshape(-1,3)
        X=G@L; m=(X[:,2]>=1)&(X[:,2]<=3); X=X[m]; G=G[m]
        Y=X[:,:2]/X[:,2:]; k=(np.abs(Y)<=R).all(1); return G[k]
    G=cloud(np.eye(3))
    if G is None: continue
    P={tuple(int(t) for t in v//np.gcd.reduce(v)) if (v//np.gcd.reduce(v)).tolist() else 0 for v in G}
    cnt.append((len(G),len(P)))
    M=np.array([[2,3,.5],[1,2,-.3],[0,0,1.]]); H=cloud(M)
    if H is not None: cg.append(len(H))
    pr=[]; seen={}
    for v in G: seen.setdefault(tuple(v//np.gcd.reduce(v)),v)
    prim=list(seen.values())
    if len(prim)>=9:
        big+=1
        # exact collinearity: det of three integer vectors = 0
        S=prim[:9]; ok=False; allp=set(seen)
        for i in range(9):
            for j in range(i):
                w=S[i]+S[j]
                if (w%2==0).all():
                    z=w//2; z=tuple(z//np.gcd.reduce(z)); ok|= z in allp and z not in (tuple(S[i]//np.gcd.reduce(S[i])),tuple(S[j]//np.gcd.reduce(S[j])))
        noncol+=not ok
c=np.array(cnt); print("trials",len(c),"mean vectors",c[:,0].mean(),"Siegel (2R)^2*int h^2 =",4*26/3,"after g,v:",np.mean(cg),len(cg))
print("distinct points mean/var",c[:,1].mean(),c[:,1].var(),"windows with>=9:",big,"without midpoint triple:",noncol)
