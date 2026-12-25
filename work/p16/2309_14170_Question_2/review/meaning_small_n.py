# Independent check of the literal Lean statement for n<=4 (all maps, inverses straight from the definition).
import itertools, networkx as nx
for n in range(5):
    T=list(itertools.product(range(n),repeat=n))
    c=lambda f,g: tuple(f[x] for x in g)      # f o g
    inv=lambda a,b: c(a,c(b,a))==a and c(b,c(a,b))==b
    G=nx.Graph(); G.add_nodes_from(T)
    loops=[a for a in T if inv(a,a)]
    G.add_edges_from((a,b) for a,b in itertools.combinations(T,2) if inv(a,b))
    real=set(map(frozenset,G.edges))
    G.add_edges_from(itertools.combinations(loops,2))  # pair of loops -> two fixed points
    if len(T)%2:                                       # parity vertex -> one fixed point
        G.add_edges_from(("*",a) for a in loops)
    phi={a:a for a in T}
    for a,b in nx.max_weight_matching(G,maxcardinality=True):
        if frozenset((a,b)) in real: phi[a]=b; phi[b]=a
    ok=all(phi[phi[a]]==a and inv(a,phi[a]) for a in T)
    print(n,len(T),"self-inverse",len(loops),"fixed",sum(phi[a]==a for a in T),"involution matching:",ok)
