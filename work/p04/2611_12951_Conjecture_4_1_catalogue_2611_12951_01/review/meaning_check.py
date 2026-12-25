# Literal transcription of the Lean definitions vs networkx, on small and extremal digraphs.
from fractions import Fraction as F
from itertools import product
import networkx as nx
def lean(n, A):            # A = set of arcs on range(n); returns None if not Eulerian
    V=range(n)
    if any((v,v) in A for v in V): return None
    out=[sum((v,w) in A for w in V) for v in V]; inn=[sum((w,v) in A for w in V) for v in V]
    if out!=inn: return None
    dist={}
    for u in V:            # HasWalk by recursion on the length, appending the last arc
        cur={u}
        for l in range(2**min(n,6)+n):
            for v in cur: dist.setdefault((u,v),l)
            cur={v for w in cur for v in V if (w,v) in A}
    if len(dist)<n*n: return None
    ecc=[max(dist[v,x] for x in V) for v in V]
    return min(min(a,b) for a,b in zip(out,inn)), ecc, F(sum(ecc),n)
def ref(n,A):
    G=nx.DiGraph(); G.add_nodes_from(range(n)); G.add_edges_from(A)
    if any(a==b for a,b in A) or not nx.is_strongly_connected(G) or any(G.in_degree(v)!=G.out_degree(v) for v in G): return None
    e=nx.eccentricity(G) if n>1 else {0:0}
    return min(min(G.in_degree(v),G.out_degree(v)) for v in G),[e[v] for v in range(n)],F(sum(e.values()),n)
for n in range(1,5):       # all digraphs, loops included for n<=3
    P=[(i,j) for i in range(n) for j in range(n) if n<=3 or i!=j]; c=0; best=None
    for b in product((0,1),repeat=len(P)):
        A={p for p,x in zip(P,b) if x}; r=lean(n,A); assert r==ref(n,A)
        if r: c+=1; s=r[2]-F(3*n,r[0]+2); best=s if best is None else max(best,s)
    print("n",n,"labelled Eulerian digraphs",c,"max avec-3n/(delta+2) =",best)
def ext(d,k):
    s=d+2;A=set()
    for i in range(k):
        miss={(0,1),(1,2),(2,0),(1,0)}
        A|={(i*s+x,i*s+y) for x in range(s) for y in range(s) if x!=y and (x,y) not in miss}
        A.add((i*s+1,((i+1)%k)*s))
    return k*s,A
for d in range(1,6):
    for k in range(2,6):
        n,A=ext(d,k); r=lean(n,A); assert r==ref(n,A) and r[0]==d
        print("D",d,k,"avec",r[2],"avec-3n/(d+2)",r[2]-F(3*n,d+2))
