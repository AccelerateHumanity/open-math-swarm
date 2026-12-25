"""Sanity checks (not part of the proof).
A. Quiver x -al-> y -be-> z with a loop rho at y, I=(rho^2, be al - be rho al).  Checks on
   explicit structure constants over F_p that al'=(1-rho)al turns the presentation into the
   special biserial one, and that be al != 0 (so the presentation (Q,I) itself is not s.b.).
B. For Dynkin quivers of type A,D,E (split algebras) every positive root r has q(r)=1, while a
   vector divisible by t>=2 has q divisible by t^2: the divisibility used in Step 1.
C. For path algebras of Dynkin quivers, the Hom matrix from the AR quiver over a split field:
   magnitude = h-1 (BHK Thm 4.3), computed from the Euler form."""
import itertools
from fractions import Fraction
def partA(p):
    # basis of kQ/(rho^2): paths; the relation is imposed by be*al := be*rho*al
    B=['ex','ey','ez','al','be','rho','rhoal','berho','berhoal']
    s={'ex':'x','ey':'y','ez':'z','al':'x','be':'y','rho':'y','rhoal':'x','berho':'y','berhoal':'x'}
    t={'ex':'x','ey':'y','ez':'z','al':'y','be':'z','rho':'y','rhoal':'y','berho':'z','berhoal':'z'}
    tab={('rho','al'):'rhoal',('be','rho'):'berho',('be','al'):'berhoal',('be','rhoal'):'berhoal',('berho','al'):'berhoal'}
    def mb(u,v):
        if s[u]!=t[v]: return None
        if u[0]=='e' and u in('ex','ey','ez'): return v
        if v in('ex','ey','ez'): return u
        return tab.get((u,v))
    def mul(a,b):
        r={}
        for u,c in a.items():
            for v,d in b.items():
                w=mb(u,v)
                if w: r[w]=(r.get(w,0)+c*d)%p
        return {w:c for w,c in r.items() if c}
    for u,v,w in itertools.product(B,repeat=3):
        assert mul(mul({u:1},{v:1}),{w:1})==mul({u:1},mul({v:1},{w:1}))
    al2=mul({'ey':1,'rho':p-1},{'al':1})
    assert mul({'be':1},{'al':1}) and not mul({'be':1},al2) and not mul({'rho':1},{'rho':1})
    assert mul({'rho':1},al2)=={'rhoal':1} and mul(mul({'be':1},{'rho':1}),al2)=={'berhoal':1}
for p in (2,3,5): partA(p)
def dyn(T,n):
    if T=='A': return [(i,i+1) for i in range(n-1)]
    if T=='D': return [(i,i+1) for i in range(n-2)]+[(n-3,n-1)]
    return [(i,i+1) for i in range(n-2)]+[(2,n-1)]
def roots(n,E):
    q=lambda v: sum(x*x for x in v)-sum(v[a]*v[b] for a,b in E)
    S={tuple(int(i==j) for j in range(n)) for i in range(n)}; fr=list(S)
    while fr:
        nx=[]
        for r in fr:
            for i in range(n):
                v=list(r); v[i]+=1; v=tuple(v)
                if v not in S and q(v)==1: S.add(v); nx.append(v)
        fr=nx
    return sorted(S),q
def magn(n,E,R):
    eu=lambda x,y: sum(a*b for a,b in zip(x,y))-sum(x[a]*y[b] for a,b in E)
    # representation-directed hereditary: at most one of Hom, Ext^1 is nonzero
    Z=[[Fraction(max(eu(x,y),0)) for y in R] for x in R]
    m=len(R); A=[Z[i]+[Fraction(1)] for i in range(m)]
    for c in range(m):
        piv=next(r for r in range(c,m) if A[r][c]!=0); A[c],A[piv]=A[piv],A[c]
        d=A[c][c]; A[c]=[x/d for x in A[c]]
        for r in range(m):
            if r!=c and A[r][c]!=0:
                f=A[r][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return sum(A[i][m] for i in range(m))
for T,n,h in [('A',1,2),('A',4,5),('D',4,6),('D',5,8),('D',6,10),('E',6,12),('E',7,18)]:
    E=dyn(T,n); R,q=roots(n,E)
    assert len(R)==n*h//2
    for r in R:
        assert q(r)==1
        for t in (2,3): assert q([t*x for x in r])==t*t
    mu=magn(n,E,R); assert mu==h-1,(T,n,mu); print(T,n,'rank',n,'magnitude',mu)
print('all checks passed')
