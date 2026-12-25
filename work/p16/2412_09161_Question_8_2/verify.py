# Independent check (networkx) of every graph printed by pent.cpp; prints the certificate of the first one.
import sys,re,networkx as nx
Gs=[]
for line in open(sys.argv[1]):
    if not line.startswith('SOL'): continue
    F=[list(map(int,x.split(','))) for x in re.findall(r'\[([\d,]+)\]',line)]
    assert sorted(map(len,F))==[5]*27+[13]
    darts=[(f[i],f[(i+1)%len(f)]) for f in F for i in range(len(f))]
    assert len(set(darts))==len(darts)==148 and all((b,a) in set(darts) and a!=b for a,b in darts)
    assert all(len(set(f))==len(f) for f in F)
    G=nx.Graph(darts); assert G.number_of_nodes()==48 and G.number_of_edges()==74
    # rotation at each vertex is one cycle
    nxt={}
    for f in F:
        for i in range(len(f)): nxt[(f[i],f[i-1])]=f[(i+1)%len(f)]
    for v in G:
        s=x=next(iter(G[v]));k=0
        while True:
            x=nxt[v,x];k+=1
            if x==s:break
        assert k==G.degree(v)
    assert 48-74+28==2 and nx.check_planarity(G)[0] and nx.node_connectivity(G)==3
    assert not any(nx.is_isomorphic(G,H) for H in Gs); Gs.append(G)
    print('ok; degrees',{d:sum(1 for v in G if G.degree(v)==d) for d in set(dict(G.degree()).values())})
print(len(Gs),'pairwise non-isomorphic 3-connected plane graphs with 27 pentagons and one 13-gon')
