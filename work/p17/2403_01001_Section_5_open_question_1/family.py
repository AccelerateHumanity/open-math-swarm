"""H_k: A={a1..ak}, w, Z path on k^2+1 vertices; edges {z_j,z_j+1}, A+z_j, {x}+Z (x in A+w).
Checks b=k+1, bL=1, (a1..ak,w) valid & optimal, its smallest lazy burning subset has size k."""
import itertools
def test(k):
    L=k*k+1; A=list(range(k)); w=k; Z=list(range(k+1,k+1+L)); n=k+1+L; full=(1<<n)-1
    m=lambda s:sum(1<<x for x in s)
    E=[m(Z[j:j+2]) for j in range(L-1)]+[m(A+[z]) for z in Z]+[m([x]+Z) for x in A+[w]]
    def st(F):
        G=F
        for e in E:
            r=e&~F
            if r and not r&(r-1): G|=r
        return G
    def lazy(s):
        F=m(s)
        while st(F)!=F: F=st(F)
        return F==full
    layer={0}; b=0
    while full not in layer:
        b+=1; layer={st(F)|1<<x for F in layer for x in range(n) if not F>>x&1}
    F=0
    for s in A+[w]:
        assert not F>>s&1; F=st(F)|1<<s
    assert F==full
    bL=next(r for r in range(1,n) if any(lazy(c) for c in itertools.combinations(range(n),r)))
    g=next(r for r in range(1,n) if any(lazy(c) for c in itertools.combinations(A+[w],r)))
    print(k,"n",n,"b",b,"bL",bL,"smallest lazy subset of S",g); assert (b,bL,g)==(k+1,1,k)
for k in (2,3,4): test(k)
