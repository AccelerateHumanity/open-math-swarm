"""Independent reviewer check (exact rationals). For each (N,h): build only the N vertices of the
cluster simplex, compute barycentric coordinates by inverting the matrix (not from the formula for l),
then get the exact least mu with K inside mu*S for K = cube, and for K = cross-polytope and the
dual simplex. Compare with n+2-N/h. Also checks the Hadamard gap claim numerically."""
from fractions import Fraction as F
import math
def paley1(q):
    qr={x*x%q for x in range(1,q)}; chi=lambda x:0 if x%q==0 else (1 if x%q in qr else -1)
    m=q+1; H=[[0]*m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            if i==0: H[i][j]=1
            elif j==0: H[i][j]=-1
            else: H[i][j]=chi(i-j)+(1 if i==j else 0)
    return H
def kron(A,B): return [[a*b for a in r for b in s] for r in A for s in B]
S2=[[1,1],[1,-1]]
had={1:[[1]]}
for k in (2,4,8,16,32): had[k]=kron(S2,had[k//2])
for q in (3,7,11,19,23,31,43): had.setdefault(q+1,paley1(q))
had[40]=kron(S2,had[20]); 
for m in list(had):
    H=had[m]; assert all(abs(x)==1 for r in H for x in r)
    assert all(sum(a*b for a,b in zip(H[i],H[j]))==0 for i in range(m) for j in range(i))
    had[m]=[[x*r[0] for x in r] for r in H]
def inv(A):
    n=len(A); M=[list(map(F,r))+[F(i==j) for j in range(n)] for i,r in enumerate(A)]
    for c in range(n):
        p=next(i for i in range(c,n) if M[i][c]!=0); M[c],M[p]=M[p],M[c]
        d=M[c][c]
        if d!=1: M[c]=[x/d if x else x for x in M[c]]
        for i in range(n):
            f=M[i][c]
            if i!=c and f: M[i]=[x-f*y if y else x for x,y in zip(M[i],M[c])]
    return [r[n:] for r in M]
def least_mu(V,kind):
    """V: N vertices with centroid 0 in R^n. exact least mu with K in mu*conv V."""
    N=len(V); assert all(sum(c)==0 for c in zip(*V))
    # barycentric coords: c_j(x)= B[j][:n].x + B[j][n]
    B=inv([[V[j][k] for j in range(N)] for k in range(N-1)]+[[1]*N])
    assert all(r[-1]==F(1,N) for r in B)
    L=[r[:-1] for r in B]
    norm=(lambda r:sum(map(abs,r))) if kind=='cube' else (lambda r:max(map(abs,r)))
    return N*max(norm(r) for r in L), L
cnt=0
for N in range(2,49):
    n=N-1
    for h in had:
        if not(h<N<=2*h): continue
        R=N-h; r=1
        while 2*r<=R: r*=2
        s=R-r; H=had[h]; Z=had[r]
        sm=[(i,e) for i in range(r) for e in ((1,-1) if i<s else (0,))]
        low=[[z for z in Z[i]]+[e if t==i else 0 for t in range(s)] for i,e in sm]
        mid=[F(-sum(c),h) for c in zip(*low)]
        V=[H[j][1:]+mid for j in range(h)]+[[0]*(h-1)+x for x in low]
        assert len(V)==N and all(len(v)==n for v in V) and all(abs(x)<=1 for v in V for x in v)
        mu,L=least_mu(V,'cube'); b=n+2-F(N,h)
        assert mu==b,(N,h,mu,b)
        W=[[-F(N)/mu*x for x in l] for l in L]
        assert all(sum(map(abs,w))<=1 for w in W)
        m2,_=least_mu(W,'cross'); assert m2<=b and m2>=n,(N,h,m2,b)
        cnt+=1
print("cluster simplex verified, cube and cross-polytope:",cnt,"pairs")
# gap: next number 2^a 12^b after N/2
T=sorted(2**a*12**b for a in range(80) for b in range(25) if 2**a*12**b<2**80)
import bisect
for lo,hi in ((1,10),(10,20),(20,40),(40,60),(60,79)):
    print(f"max ratio of consecutive 2^a12^b in [2^{lo},2^{hi}]:",max(T[i+1]/T[i] for i in range(len(T)-1) if 2**lo<=T[i]<2**hi))
