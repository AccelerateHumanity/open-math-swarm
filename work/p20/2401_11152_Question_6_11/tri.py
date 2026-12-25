"""Generalised 4-dim triangulations: independent face counting and pseudomanifold test.
A gluing is (s, i, t, sigma): facet opposite i of simplex s -> simplex t, vertex x |-> sigma[x], sigma[i] = opposite vertex in t."""
from itertools import combinations, permutations
def closed(n, gl):
    used=set()
    for s,i,t,p in gl:
        assert sorted(p)==list(range(5))
        a,b=(s,i),(t,p[i]); assert a!=b and a not in used and b not in used
        used|={a,b}
    return len(used)==5*n
def connected(n,gl):
    seen={0};
    while True:
        new=set(seen)
        for s,i,t,p in gl:
            if s in new or t in new: new|={s,t}
        if new==seen: return len(seen)==n
        seen=new
def orbits(n,gl,k):
    """orbits of ORDERED (k+1)-tuples of distinct vertices; returns (#k-faces, no face self-identified nontrivially)"""
    items=[(s,)+q for s in range(n) for q in permutations(range(5),k+1)]
    par={x:x for x in items}
    def f(x):
        while par[x]!=x: par[x]=par[par[x]]; x=par[x]
        return x
    for s,i,t,p in gl:
        for q in permutations([x for x in range(5) if x!=i],k+1):
            par[f((s,)+q)]=f((t,)+tuple(p[x] for x in q))
    # unordered faces
    cls={}; good=True
    par2={}
    def g(x):
        while par2[x]!=x: par2[x]=par2[par2[x]]; x=par2[x]
        return x
    for x in items: par2.setdefault(f(x),f(x))
    for s in range(n):
        for c in combinations(range(5),k+1):
            rs=[f((s,)+q) for q in permutations(c)]
            if len(set(rs))<len(rs): good=False
            for r in rs[1:]: par2[g(r)]=g(rs[0])
    return len({g(r) for r in list(par2)}),good
def fvector(n,gl):
    r=[orbits(n,gl,k) for k in range(4)]
    return [x[0] for x in r]+[n], all(x[1] for x in r)
def edge_links(n,gl):
    """Euler characteristic of the link of each edge class: list of chi (2 = sphere)."""
    # corners: (s, edge); vertices of link: (s,edge,x), edges: (s,edge,{x,y}), glued by facets containing edge
    from collections import defaultdict
    def uf(items,maps):
        par={x:x for x in items}
        def f(x):
            while par[x]!=x: par[x]=par[par[x]]; x=par[x]
            return x
        for a,b in maps: par[f(a)]=f(b)
        return f
    E=[(s,e) for s in range(n) for e in combinations(range(5),2)]
    srt=lambda t:tuple(sorted(t))
    maps=[];mv=[];me=[]
    for s,i,t,p in gl:
        R=[x for x in range(5) if x!=i]
        for e in combinations(R,2):
            e2=srt(p[x] for x in e); maps.append(((s,e),(t,e2)))
            o=[x for x in R if x not in e]
            for x in o: mv.append(((s,e,x),(t,e2,p[x])))
            me.append(((s,e,srt(o)),(t,e2,srt(p[x] for x in o))))
    fe=uf(E,maps)
    V=[(s,e,x) for s,e in E for x in range(5) if x not in e]
    G=[(s,e,q) for s,e in E for q in combinations([x for x in range(5) if x not in e],2)]
    fv=uf(V,mv); fg=uf(G,me)
    chi=defaultdict(int)
    for s,e in E: chi[fe((s,e))]+=1
    for v in {fv(v) for v in V}: chi[fe(v[:2])]+=1
    for v in {fg(v) for v in G}: chi[fe(v[:2])]-=1
    return sorted(chi.values())
