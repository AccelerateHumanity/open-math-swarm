"""Check of the construction: planarity, exact number of induced C_{2k+1}, comparison with h_k(n), for every n in a range.
Also checks the 10-vertex example.  Direct search, no use of the formula when counting."""
import networkx as nx, math
from itertools import combinations
def build(x):
    k=len(x); G=nx.Graph()
    for i,a in enumerate(x):
        for j in range(a): G.add_edge(('H',i),(i,j)); G.add_edge(('H',i+1),(i,j))
    G.add_edges_from([(('H',0),('H',k)),('w',('H',0)),('w',('H',k)),('w',(0,0)),('w',(k-1,0))])
    return nx.convert_node_labels_to_integers(G)
def induced(G,L):
    t=0
    def ext(p,forb):
        nonlocal t
        for v in G[p[-1]]:
            if v<=p[0] or v in forb: continue
            if len(p)==L-1: t+= v>p[1] and p[0] in G[v]
            elif p[0] not in G[v]: ext(p+[v],forb|set(G[p[-1]])|{v})
    for s in G:
        for a in G[s]:
            if a>s: ext([s,a],{s,a}|set())
    return t
def h(n,k): return math.prod((n-k-1+i)//k for i in range(k))
for k,top in ((3,27),(4,24),(5,24)):
    for n in range(4*k+2,top):
        S=n-k-2; x=[(S+i)//k for i in range(k)]
        G=build(x); assert len(G)==n and nx.check_planarity(G)[0]
        mid=math.prod(x[1:-1]); f=math.prod(x)+(x[0]+x[-1]-2)*mid
        c=induced(G,2*k+1)
        print(k,n,x,'count',c,'formula',f,'h',h(n,k)); assert c>=f>h(n,k)
E10="12 23 14 34 45 06 26 37 67 08 58 78 09 19 59".split()
G=nx.Graph((int(a),int(b)) for a,b in E10)
c=sum(1 for S in combinations(G,7) if (H:=G.subgraph(S)).number_of_edges()==7 and nx.is_connected(H) and all(d==2 for _,d in H.degree()))
print('10-vertex graph: planar',nx.check_planarity(G)[0],'induced C7:',c,'h_3(10) =',h(10,3))
