"""Independent check (networkx): counts automorphisms by exhaustive isomorphism search."""
import itertools, networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
def prod(V,A,W,B):
    P=[(u,i) for u in V for i in W]
    return P,(lambda x,y:A(x[0],y[0]) and B(x[1],y[1]))
def G(V,A):
    g=nx.Graph(); g.add_nodes_from(V)
    g.add_edges_from((x,y) for x in V for y in V if A(x,y)); return g
def aut(V,A): g=G(V,A); return sum(1 for _ in GraphMatcher(g,g).isomorphisms_iter())
D=list(itertools.product((0,1),repeat=2)); dA=lambda x,y:(x[0]|y[1])&(y[0]|x[1])
ne=lambda x,y:x!=y; path=lambda i,j:abs(i-j)==1
cyc=lambda n:(lambda i,j:(i-j)%n in(1,n-1))
L=[0,1]; lA=lambda i,j:i|j
def run(name,n,adj):
    V,A=prod(D,dA,range(n),adj); g=G(V,A)
    nb={frozenset(g[v]) for v in V}
    a=aut(V,A); b=aut(*prod(V,A,[0,1],ne)); c=aut(*prod(V,A,range(4),path))
    print(name,"loops",nx.number_of_selfloops(g),"conn",nx.is_connected(g),"bip",nx.is_bipartite(g),
      "twinfree",len(nb)==len(V),"|Aut G|",a,"|Aut GxK2|",b,"|Aut GxP4|",c)
run("K3",3,ne); run("K4",4,ne); run("C5",5,cyc(5))
# L is not a factor of Delta x K3: all 2^21 symmetric relations (loops allowed) on 6 vertices with 18 arcs
V,A=prod(D,dA,range(3),ne); g=G(V,A); ds=sorted(d for _,d in g.degree())
P=[(i,j) for i in range(6) for j in range(i,6)]; n=f=0
for m in range(1<<21):
    # arcs = 18, neighbourhood sizes [2,2,2,4,4,4]
    d=[0]*6; k=m
    if not 9<=bin(m).count("1")<=18: continue
    for (i,j) in P:
        if k&1:
            d[i]+=1
            if i!=j:d[j]+=1
        k>>=1
    if d!=[2,2,2,4,4,4]: continue
    n+=1; E={P[t] for t in range(21) if m>>t&1}
    h=G(*prod(range(6),lambda i,j:(min(i,j),max(i,j)) in E,L,lA))
    if nx.number_of_selfloops(h)==0 and nx.is_isomorphic(g,h): f+=1
print("candidate cofactors",n,"with L x cofactor = Gamma:",f)
