"""Compare the Lean definitions with the paper's on small n, and test the statement itself.
Part 1: every set of arcs (loops included) on n<=4 vertices, one colour: Lean definition of spanning
arborescence versus the paper's (underlying undirected graph a spanning tree, all in-degrees <= 1).
Also two colours (parallel arcs) for n<=3.
Part 2: every (n-1)-tuple of spanning arborescences for n<=4: a properly out-coloured spanning
arborescence exists in the disjoint union."""
from itertools import product, combinations
def lean(n,F):
    for r in range(n):
        if any(v==r for _,v,_ in F): continue
        if len({v for _,v,_ in F})!=len(F): continue
        seen={r}; st=[r]
        while st:
            x=st.pop()
            for u,v,_ in F:
                if u==x and v not in seen: seen.add(v); st.append(v)
        if len(seen)==n: return True
    return False
def paper(n,F):
    if len(F)!=n-1 or len({v for _,v,_ in F})!=len(F): return False
    p=list(range(n))
    def f(x):
        while p[x]!=x: x=p[x]
        return x
    for u,v,_ in F:
        a,b=f(u),f(v)
        if a==b: return False
        p[a]=b
    return True
for n,k in [(1,1),(2,1),(3,1),(4,1),(1,2),(2,2),(3,2)]:
    arcs=list(product(range(n),range(n),range(k))); tot=good=bad=0
    for m in range(1<<len(arcs)):
        F=[a for i,a in enumerate(arcs) if m>>i&1]
        x=lean(n,F); tot+=1; good+=x; bad+= x!=paper(n,F)
    print(f"n={n} colours={k}: {tot} arc sets, {good} arborescences, {bad} disagreements")
def out(F): return len({(u,c) for u,_,c in F})==len(F)
for n in range(1,5):
    arcs=[(u,v) for u in range(n) for v in range(n) if u!=v]
    T=[F for F in combinations(arcs,n-1) if paper(n,[(u,v,0) for u,v in F])]
    tot=bad=0
    for tup in product(T,repeat=n-1):
        tot+=1; col={}
        for c,A in enumerate(tup):
            for a in A: col.setdefault(a,[]).append(c)
        ok=any(out([(u,v,c) for (u,v),c in zip(F,cs)])
               for F in T if all(a in col for a in F) for cs in product(*(col[a] for a in F)))
        bad+= not ok
    print(f"n={n}: {len(T)} arborescences, {tot} tuples, {bad} without properly out-coloured one")
