"""Test of the Theorem in writeup.md: random connected graphs with a cycle, girth >= 8h-6 (h=2,3),
cells cut at depth = j mod h, optimal pebbling configurations in cells, and the greedy cop
strategy of the proof played against EVERY robber line of play."""
import random, itertools, networkx as nx, sys
def reach(T,C,z,par=None):
    return C.get(z,0)+sum(reach(T,C,c,z)//2 for c in T[z] if c!=par)
def optimal(T):
    V=list(T)
    for m in range(1,len(V)+1):
        for comb in itertools.combinations_with_replacement(V,m):
            C={}
            for x in comb: C[x]=C.get(x,0)+1
            if all(reach(T,C,z)>=1 for z in V):
                assert m<=-(-2*len(V)//3); return C
def cells(G,h):
    root=random.choice(list(G)); T=nx.Graph(nx.random_spanning_tree(G,weight=None)) 
    d=nx.single_source_shortest_path_length(T,root); par=dict(nx.bfs_predecessors(T,root))
    j=min(range(h),key=lambda j:sum(1 for v in G if v!=root and d[v]%h==j))
    F=T.copy()
    for v in G:
        if v!=root and d[v]%h==j: F.remove_edge(v,par[v])
    L=[F.subgraph(c).copy() for c in nx.connected_components(F)]
    assert len(L)<=1+len(G)/h
    return L
def play(G,C0,r):
    longest=0
    for v0 in G:
        if C0.get(v0,0): continue
        B=G.subgraph(nx.single_source_shortest_path_length(G,v0,cutoff=2*r)).copy()
        assert nx.is_tree(B)
        def go(C,v,t):
            nonlocal longest
            assert t<r,"not captured in r rounds"
            par=dict(nx.bfs_predecessors(B,v)); N=dict(C); moved=False
            for u,p in par.items():
                k=C.get(u,0)//2
                if k: N[u]-=2*k; N[p]=N.get(p,0)+k; moved=True
            assert moved
            longest=max(longest,t+1)
            if N.get(v,0): return
            for w in [v]+list(G[v]):
                if not N.get(w,0): go(N,w,t+1)
        go(dict(C0),v0,0)
    return longest
random.seed(1); cnt=0; best=0; ex=0
for trial in range(400):
    h=random.choice([2,3,3,3]); r=2*h-2; g=8*h-6
    base=random.choice([nx.cycle_graph(3),nx.complete_graph(4),nx.complete_bipartite_graph(2,3),nx.complete_bipartite_graph(3,3)])
    G=nx.Graph(); k=100
    G.add_nodes_from(base)
    s=-(-g//nx.girth(base))
    for a,b in base.edges:
        L=s+random.randint(0,2); P=[a]+list(range(k,k+L-1))+[b]; k+=L; nx.add_path(G,P)
    for _ in range(random.randint(0,len(G))):
        G.add_edge(random.choice(list(G)),k); k+=1
    assert nx.girth(G)>=g
    cs=cells(G,h)
    if max(map(len,cs))>9: continue
    C={}
    for T in cs: C.update(optimal(T))
    n=len(G); assert sum(C.values())<=2*n/3+2/3*(1+n/h)+1e-9
    best=max(best,play(G,C,r)); cnt+=1
print("instances",cnt,"all won; longest game",best)
