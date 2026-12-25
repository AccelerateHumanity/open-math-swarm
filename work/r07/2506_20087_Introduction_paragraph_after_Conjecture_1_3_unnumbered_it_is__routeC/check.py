# Independent re-check of route A's counterexample (11 vertices, 25 edges).
import networkx as nx
def ham(G):
    n=len(G); V=list(G); s=V[0]
    def go(v,seen):
        if len(seen)==n: return G.has_edge(v,s)
        return any(go(w,seen|{w}) for w in G[v] if w not in seen)
    return go(s,frozenset([s]))
k4=lambda G: len(G)>4 and min(d for _,d in G.degree())>=4 and nx.node_connectivity(G)>=4
G=nx.Graph([(p,5+i) for p in range(4) for i in range(6) if not(p==i and i<3)]+[(4,5),(4,6),(4,7),(4,3)])
print(len(G),G.number_of_edges(),"4-conn",k4(G),"ham",ham(G),"bip",nx.is_bipartite(G))
key=lambda H: frozenset(frozenset(e) for e in H.edges())
bad=[]; seen=set(); contr=0
def subs(H):               # all 4-connected spanning subgraphs of H
    k=key(H)
    if k in seen or not k4(H): return
    seen.add(k)
    if not ham(H): bad.append(H.copy())
    for a,b in list(H.edges()):
        if H.degree(a)>4 and H.degree(b)>4:
            K=H.copy(); K.remove_edge(a,b); subs(K)
subs(G); print("4-conn nonham spanning subgraphs of G (1 = only G):",len(bad)); bad.clear()
level=[G]
while len(level[0])>5:     # every contraction down to 5 vertices
    nxt={}
    for H in level:
        for a,b in H.edges():
            a,b=min(a,b),max(a,b)
            K=nx.contracted_nodes(H,a,b,self_loops=False,copy=True)
            K=nx.Graph(list(K.edges())); nxt[key(K)]=K
    level=list(nxt.values()); contr+=len(level)
    for K in level: subs(K)
print("contractions",contr,"proper 4-conn nonham minors:",len(bad))
