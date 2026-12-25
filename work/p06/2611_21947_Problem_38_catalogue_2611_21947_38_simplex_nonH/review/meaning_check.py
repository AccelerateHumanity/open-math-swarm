# Independent exact check of the two distances' defining inclusions for the simplex of the write-up.
# Works from vertices only: barycentric coordinates are obtained by inverting [v|1], not from the l-table.
from fractions import Fraction as F
import itertools
def syl(r):
    H=[[1]]
    while len(H)<r: H=[a+a for a in H]+[a+[-x for x in a] for a in H]
    return H
def paley12():
    q=11; sq={i*i%q for i in range(1,q)}; chi=lambda a:0 if a%q==0 else(1 if a%q in sq else -1)
    H=[[1]*12]+[[-1]+[chi(j-i)+(i==j) for j in range(q)] for i in range(q)]
    H=[[x*row[0] for x in row] for row in H]
    assert all(sum(a*b for a,b in zip(H[i],H[j]))==12*(i==j) for i in range(12) for j in range(12))
    return H
def inv(A):
    n=len(A); M=[list(map(F,A[i]))+[F(i==j) for j in range(n)] for i in range(n)]
    for c in range(n):
        p=next(r for r in range(c,n) if M[r][c]!=0); M[c],M[p]=M[p],M[c]
        d=M[c][c]; M[c]=[x/d for x in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                f=M[r][c]; M[r]=[x-f*y for x,y in zip(M[r],M[c])]
    return [row[n:] for row in M]
def verts(N,h):
    H=paley12() if h==12 else syl(h); R=N-h; r=1
    while 2*r<=R: r*=2
    s=R-r; Z=syl(r); w=[2 if i<s else 1 for i in range(r)]
    c=[-F(sum(w[i]*Z[i][k] for i in range(r)),h) for k in range(r)]
    V=[[F(x) for x in H[j][1:]]+c+[F(0)]*s for j in range(h)]
    for i in range(r):
        for sg in ((1,-1) if i<s else (0,)):
            V.append([F(0)]*(h-1)+[F(x) for x in Z[i]]+[F(sg if k==i else 0) for k in range(s)])
    return V
cnt=0
for N in range(2,33):
    for h in (1,2,4,8,12,16):
        if not(h<N<=2*h): continue
        n=N-1; V=verts(N,h); assert len(V)==N and all(len(v)==n for v in V)
        assert all(sum(v[k] for v in V)==0 for k in range(n))            # centroid 0 = centre of cube
        assert all(abs(x)<=1 for v in V for x in v)                      # S in cube
        Ai=inv([v+[F(1)] for v in V])                                    # lam_j(x)= sum x_k Ai[k][j] + Ai[n][j]
        assert all(Ai[n][j]==F(1,N) for j in range(N))
        L=[[Ai[k][j] for k in range(n)] for j in range(N)]
        mu=max(N*sum(map(abs,l)) for l in L)                             # least mu with cube in mu*S
        assert mu==n+2-F(N,h), (N,h,mu)
        # cross-polytope: S' = conv(-(N/mu) l_j); S' in B_1 and B_1 in mu S'
        W=[[-N/mu*x for x in l] for l in L]
        assert all(sum(map(abs,x))<=1 for x in W)
        Bi=inv([v+[F(1)] for v in W])
        assert all(Bi[n][j]==F(1,N) for j in range(N))
        assert max(N*max(abs(Bi[k][j]) for k in range(n)) for j in range(N))<=mu
        cnt+=1
print("ok",cnt,"pairs (N,h)")
