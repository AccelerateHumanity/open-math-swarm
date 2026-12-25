# independent check of the order-62 counterexample with networkx (all simple x-y paths)
import networkx as nx
lab=[2,0,0,3,0,3,0,4,5,4,1,6,1,6,1,1,7,2,7,0,0,8,0,8,0,9,5,9,1,10,1,10,1,1,2]
E=[(i,i+1) for i in range(36)]; t=37; g={}
for i,l in enumerate(lab,1):
    if l<2: E+=[(i,t),(t,0 if l==0 else 36)]; t+=1
    else:
        if l not in g: g[l]=t; t+=1
        E.append((i,g[l]))
G=nx.Graph(E); print(G.order(),G.size(),'2-conn',nx.is_biconnected(G),'T degs',sorted(G.degree(v) for v in range(37,62)))
print('unbound internals', all(any(w>36 for w in G[i]) for i in range(1,36)), 'P induced', G.subgraph(range(37)).size()==36)
from collections import Counter
c=Counter(len(p) for p in nx.all_simple_paths(G,0,36)); print('paths',sum(c.values()),'max order',max(c),'number longest',c[max(c)])
n=0
def dfs(v,vis):
    global n;n+=1
    if v==36:return
    for w in G[v]:
        if w not in vis: dfs(w,vis|{w})
dfs(0,{0});print('dfs nodes',n)
N=sum(sum(1<<w for w in G[v])<<(62*v) for v in G)
D=0
for v in range(1,62):
    if v==36: continue
    nb=sorted(G[v]); nb+= [v]*(3-len(nb)); assert len(nb)==3
    for k,w in enumerate(nb): D|=w<<(18*v+6*k)
print('N',N);print('D',D);print('x',sorted(G[0]),'y',sorted(G[36])); print({t:sorted(G[t]) for t in range(37,62)})
