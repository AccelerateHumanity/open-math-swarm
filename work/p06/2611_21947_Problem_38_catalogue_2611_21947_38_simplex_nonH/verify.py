"""Exact check (rational arithmetic) of the cluster simplex of the write-up.
For N=n+1 non-Hadamard and h a Hadamard order with h<N<=2h it builds the simplex S and
checks: S in [-1,1]^n, centroid 0, dual functionals, cube in mu*S with mu = n+2-(n+1)/h."""
from fractions import Fraction as F
def kron(A,B): return [[a*b for a in ra for b in rb] for ra in A for rb in B]
def paley(q):
    sq={x*x%q for x in range(1,q)}; chi=lambda a:0 if a%q==0 else (1 if a%q in sq else -1)
    return [[1]*(q+1)]+[[1]+[(-1 if i==j else chi(i-j)) for j in range(q)] for i in range(q)]
def had(h):
    if h==1: return [[1]]
    if h==2: return [[1,1],[1,-1]]
    if h%2==0 and h>4 and had(h//2): return kron([[1,1],[1,-1]],had(h//2))
    if h==4: return kron(had(2),had(2))
    q=h-1
    if h%4==0 and all(q%p for p in range(2,q)): return paley(q)
    return None
def normal(H): return [[x*r[0] for x in r] for r in H]     # first column = 1
def config(N,h):
    H=normal(had(h)); R=N-h; r=1
    while 2*r<=R: r*=2
    s=R-r; Z=normal(had(r)); w=[2 if i<s else 1 for i in range(r)]
    V=[];L=[]
    z1=[F(-sum(w[i]*Z[i][k] for i in range(r)),h) for k in range(r)]
    for j in range(h):
        V.append([F(x) for x in H[j][1:]]+z1+[F(0)]*s)
        L.append([F(x,h) for x in H[j][1:]]+[F(-1,N) if k==0 else F(0) for k in range(r)]+[F(0)]*s)
    for i in range(r):
        for sg in ([1,-1] if i<s else [1]):
            e=[F(sg) if t==i else F(0) for t in range(s)]
            V.append([F(0)]*(h-1)+[F(x) for x in Z[i]]+e)
            L.append([F(0)]*(h-1)+[F(Z[i][k],r*w[i])-(F(1,N) if k==0 else 0) for k in range(r)]+[x/2 for x in e])
    return V,L
def check(N,h):
    V,L=config(N,h); n=N-1
    assert len(V)==N and all(len(v)==n for v in V)
    assert all(abs(x)<=1 for v in V for x in v)
    assert all(sum(v[k] for v in V)==0 and sum(l[k] for l in L)==0 for k in range(n))
    for i in range(N):
        for j in range(N):
            assert sum(a*b for a,b in zip(L[i],V[j]))==(i==j)-F(1,N)
    mu=max(N*sum(abs(x) for x in l) for l in L)
    assert mu==n+2-F(N,h),(N,h,mu)
    return mu
if __name__=="__main__":
    HS=[h for h in range(1,65) if had(h)]
    print("orders used",HS); c=0
    for N in range(3,61):
        best=None
        for h in HS:
            if h<N<=2*h:
                mu=check(N,h); c+=1
                best=mu if best is None else min(best,mu)
        print("n=%d best bound n + %s"%(N-1,best-(N-1)),"(n+1 Hadamard)" if N in HS else "")
    print("checked",c,"pairs (N,h)")
