import numpy as np, networkx as nx
from itertools import combinations
from networkx.generators.atlas import graph_atlas_g
def rho(L): return np.linalg.eigvalsh(L)[-1]
def tok(G,k):
    V=list(combinations(range(len(G)),k)); I={frozenset(v):i for i,v in enumerate(V)}; L=np.zeros((len(V),)*2)
    for S,i in I.items():
        for u,v in G.edges():
            if (u in S)!=(v in S):
                L[i,i]+=1; L[i,I[S^{u,v}]]-=1
    return L
c=0;m=9
for G in graph_atlas_g():
    n=len(G)
    if n<4: continue
    G=nx.convert_node_labels_to_integers(G)
    a=rho(tok(G,1)); eq2=rho(tok(G,2))-a; eqall=all(rho(tok(G,k))-a<1e-8 for k in range(2,n//2+1))
    if eq2<1e-8 or eqall: print(n,sorted(d for _,d in G.degree()),"conn" if nx.is_connected(G) else "disc",eq2<1e-8,eqall)
    elif nx.is_connected(G): m=min(m,eq2); c+=1
print("strict connected",c,"min gap",m)
