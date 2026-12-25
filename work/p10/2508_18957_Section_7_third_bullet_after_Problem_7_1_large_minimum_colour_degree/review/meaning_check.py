"""Independent check of the construction, transcribing the Lean `link` table and inequality (2) of the paper.
Part 1: whole graph for k=0,1: simple, symmetric, connected, number of vertices, minimum colour degrees.
Part 2: k=0: SAT test of the whole 147-vertex graph (majority 3-partition, classes may be empty).
Part 3: k=0,1,2: one gadget with S in class 0, all labellings up to permutation inside P,Q,W."""
from itertools import combinations, product
from collections import deque
def graph(k):
    n=6*k+7; s=2*k+3; V=[('a',i) for i in range(n)]; adj={v:({},{}) and [set(),set()] for v in V}
    def add(u,v,c):
        assert u!=v and v not in adj[u][0] and v not in adj[u][1]
        adj[u][c].add(v); adj[v][c].add(u)
    for S in combinations(range(n),s):
        P=[(S,'P',i) for i in range(2*k+1)]; Q=[(S,'Q',i) for i in range(2*k+1)]; W=[(S,'W',i) for i in range(2*k+2)]
        for x in P+Q+W: adj[x]=[set(),set()]
        A=[('a',i) for i in S]
        for X,Y,c in ((P,Q,0),(P,W,0),(Q,W,1),(P,A,1),(Q,A,1),(W,A,0)):
            for x in X:
                for y in Y: add(x,y,c)
    return adj
for k in (0,1):
    g=graph(k); r=next(iter(g)); seen={r}; q=deque([r])
    while q:
        u=q.popleft()
        for v in g[u][0]|g[u][1]:
            if v not in seen: seen.add(v); q.append(v)
    print('k',k,'vertices',len(g),'connected',len(seen)==len(g),'min red',min(len(g[v][0]) for v in g),'min blue',min(len(g[v][1]) for v in g))
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def solve(g,classes):
    ids={(v,c):i+1 for i,(v,c) in enumerate(product(g,range(classes)))}; top=len(ids); S=Cadical153()
    for v in g:
        S.add_clause([ids[v,c] for c in range(classes)])
        for c,d in combinations(range(classes),2): S.add_clause([-ids[v,c],-ids[v,d]])
        for col in (0,1):
            N=list(g[v][col])
            for c in range(classes):   # v in c -> at most floor(d/2) neighbours in c
                e=CardEnc.atmost([ids[u,c] for u in N],bound=len(N)//2,top_id=top,encoding=1); top=max(top,e.nv)
                for cl in e.clauses: S.add_clause(cl+[-ids[v,c]])
    # colour symmetry left unbroken; pigeonhole case split done by assumptions
    return ids,S
g=graph(0)
ids,S=solve(g,4); print('k=0, 4 classes satisfiable (paper Prop 1.7):',S.solve())
ids,S=solve(g,3); base=[('a',i) for i in range(7)]
print('k=0, 3 classes satisfiable:',S.solve())
def comps(n): return [(a,b,n-a-b) for a in range(n+1) for b in range(n+1-a)]
for k in (0,1,2):
    p=q=2*k+1; w=2*k+2; s=2*k+3; good=0; tot=0
    for a,b,c in product(comps(p),comps(q),comps(w)):
        tot+=1; A=(s,0,0); ok=True
        for own,red,blue in ((a,(b,c),(A,)),(b,(a,),(c,A)),(c,(a,A),(b,))):
            for l in range(3):
                if own[l]:
                    for nb in (red,blue):
                        t=sum(map(sum,nb)); i=sum(x[l] for x in nb)
                        if i>t-i: ok=False
        good+=ok
    print('gadget k',k,'labellings',tot,'valid',good)
