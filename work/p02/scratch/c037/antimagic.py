import networkx as nx, random
from networkx.generators.atlas import graph_atlas_g
# min colours over random local antimagic labelings of 2G: want a repeated colour (chi_la(2G)<=2n-1)
random.seed(0); bad=[];cnt=0
for G in graph_atlas_g():
    n=G.number_of_nodes()
    if n<3 or min(dict(G.degree).values())<2 or not nx.is_connected(G): continue
    cnt+=1;H=nx.disjoint_union(G,G);E=list(H.edges);best=99
    for _ in range(3000):
        L=list(range(1,len(E)+1));random.shuffle(L);s=[0]*(2*n)
        for (a,b),l in zip(E,L): s[a]+=l;s[b]+=l
        if all(s[a]!=s[b] for a,b in E):
            best=min(best,len(set(s)))
            if best<2*n: break
    if best>=2*n: bad.append((n,E,best))
print(cnt,"graphs; no repeated colour found:",bad)
