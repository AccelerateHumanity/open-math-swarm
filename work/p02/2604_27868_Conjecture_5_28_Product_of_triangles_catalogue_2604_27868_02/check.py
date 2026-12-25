# Exact check, straight from Definition 5.11 (no use of the paper's isomorphisms):
# (1) row identity between the slacks; (2) vertices of P_d by brute force over
# bases (d<=5); (3) vertex/facet incidences and hence the face lattice = those of a product of triangles.
# (4) for larger d, all 3^k points are built and tested, and the incidences checked.
import itertools, random
from fractions import Fraction as Fr
from collections import Counter
def solve(M,r):
    n=len(M[0]); A=[list(map(Fr,m))+[Fr(t)] for m,t in zip(M,r)]; p=0
    for c in range(n):
        q=next((i for i in range(p,len(A)) if A[i][c]!=0),None)
        if q is None: return None
        A[p],A[q]=A[q],A[p]; v=A[p][c]; A[p]=[t/v for t in A[p]]
        for i in range(len(A)):
            if i!=p and A[i][c]!=0:
                f=A[i][c]; A[i]=[s-f*t for s,t in zip(A[i],A[p])]
        p+=1
    return None if any(A[i][n]!=0 for i in range(p,len(A))) else [A[i][n] for i in range(n)]
def ineqs(d):
    """slacks s[(i,c)] = coef.p + const, i=0..k-1 ; plus the redundant ones ; plus equality"""
    k=d-2; N=2*k+1; x=lambda j:j-1; y=lambda j:k+j-1; z=2*k
    def row(pl,mi): 
        r=[0]*N
        for t in pl:r[t]+=1
        for t in mi:r[t]-=1
        return r
    S={}
    for i in range(k):
        j=k-i; S[i,0]=(row([x(j)],[x(j+1)] if j<k else []),0)
        j=i+1; S[i,1]=(row([y(j)],[y(j+1)] if j<k else []),0)
        r=row([x(d-2-t) for t in range(0,j-1)],[y(t) for t in range(1,j+1)]); r[z]+=j
        S[i,2]=(r,j*(d-1-j))
    red=[(row([x(j)],[]),0) for j in range(1,k+1)]+[(row([y(j)],[]),0) for j in range(1,k+1)]
    eq=row([y(j) for j in range(1,k+1)],[x(j) for j in range(1,k+1)]); eq[z]-=d-1
    return k,N,S,red,eq
ev=lambda s,p:sum(a*b for a,b in zip(s[0],p))+s[1]
for d in range(3,9):
    k,N,S,red,eq=ineqs(d)
    for _ in range(50):
        p=[Fr(random.randint(-9,9)) for _ in range(N)]
        p[-1]=Fr(sum(p[k:2*k])-sum(p[:k]),d-1)
        s={i:ev(S[i],p) for i in S}; g=lambda i:s.get((i,2),0)
        assert all(s[i,0]+s[i,1]+2*g(i)-g(i-1)-g(i+1)==2 for i in range(k))
    if d<=5:
        V=set(); allr=list(S.values())+red
        for c in itertools.combinations(allr,2*k):
            p=solve([r for r,_ in c]+[eq],[-b for _,b in c]+[0])
            if p and all(ev(s,p)>=0 for s in allr): V.add(tuple(p))
    else:
        V=set()
        for ch in itertools.product(range(3),repeat=k):
            c=[S[i,t] for i in range(k) for t in range(3) if t!=ch[i]]
            p=solve([r for r,_ in c]+[eq],[-b for _,b in c]+[0]); assert p; V.add(tuple(p))
        assert all(ev(s,p)>=0 for p in V for s in list(S.values())+red)
    pats={frozenset(i for i in S if ev(S[i],p)>0) for p in V}
    assert len(V)==3**k and pats=={frozenset(enumerate(ch)) for ch in itertools.product(range(3),repeat=k)}
    print("d =",d,"vertices",len(V),"supports = transversals: OK")
