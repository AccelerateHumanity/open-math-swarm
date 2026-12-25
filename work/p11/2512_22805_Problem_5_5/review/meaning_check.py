"""Compare the paper's condition U_phi(v) nonempty with the Lean clause, for all graphs on <=4
vertices and all maps to 4 colours; and decide C5 with constant lists of size 3,4,5 = 2d+1."""
from itertools import combinations, product
def nbrs(n,E): return [[u for u in range(n) if (min(u,v),max(u,v)) in E] for v in range(n)]
def paper(N,p):   # proper, and each non-isolated v sees some colour exactly once
    return all(p[u]!=p[v] for v in range(len(N)) for u in N[v]) and all(
        not N[v] or any([p[u] for u in N[v]].count(c)==1 for c in set(p)) for v in range(len(N)))
def lean(N,p):    # literal transcription of the second and third clauses
    n=range(len(N)); adj=lambda a,b: b in N[a]
    return all(p[u]!=p[v] for u in n for v in n if adj(u,v)) and all(
        (not any(adj(v,u) for u in n)) or any(adj(v,u) and all(p[w]!=p[u] for w in n if adj(v,w) and w!=u) for u in n) for v in n)
cnt=0
for n in range(5):
    P=list(combinations(range(n),2))
    for m in range(2**len(P)):
        N=nbrs(n,{e for i,e in enumerate(P) if m>>i&1})
        for p in product(range(4),repeat=n):
            assert paper(N,p)==lean(N,p); cnt+=1
print("definitions agree on",cnt,"pairs (graph, map)")
C5=nbrs(5,{(0,1),(1,2),(2,3),(3,4),(0,4)})
for k in (3,4,5): print("C5, constant lists of size",k,any(lean(C5,p) for p in product(range(k),repeat=5)))
