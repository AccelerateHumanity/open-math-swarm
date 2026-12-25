"""Random connected graphs glued from C5, C4, P2, P5 and small blocks (graph6, distinct up to WL hash), n in a given range.
usage: composites.py seed count nmin nmax"""
import random,sys,networkx as nx
R=random.Random(int(sys.argv[1]));cnt,a,b=map(int,sys.argv[2:5]);seen=set()
def cyc(k):return nx.cycle_graph(k)
B=[cyc(5)]*6+[cyc(4)]*2+[nx.path_graph(2)]*2+[nx.path_graph(5)]*2+[nx.path_graph(1)]*2+[cyc(3),cyc(8),nx.path_graph(3),nx.complete_bipartite_graph(2,3),nx.theta_graph(2) if hasattr(nx,'theta_graph') else cyc(7),nx.convert_node_labels_to_integers(nx.subdivision(nx.complete_graph(4))) if hasattr(nx,'subdivision') else cyc(10)]
while len(seen)<cnt:
    n=R.randint(a,b);G=nx.Graph();
    G=R.choice(B).copy()
    while len(G)<n:
        H=R.choice(B)
        if len(G)+len(H)>n+1:H=nx.path_graph(1)
        k=len(G);u=R.randrange(k);v=k+R.randrange(len(H))
        G=nx.disjoint_union(G,H)
        if len(G)>n or R.random()<.25: G=nx.convert_node_labels_to_integers(nx.contracted_nodes(G,u,v,self_loops=False))
        else: G.add_edge(u,v)
    for _ in range(R.choice([0,0,1,1,2,3])):
        x,y=R.sample(range(len(G)),2);G.add_edge(x,y)
    for *_,d in G.edges(data=True):d.clear()
    h=(len(G),nx.weisfeiler_lehman_graph_hash(G,iterations=4))
    if h in seen:continue
    seen.add(h);G=nx.Graph(G.edges());G=nx.convert_node_labels_to_integers(G)
    print(nx.to_graph6_bytes(G,header=False).decode().strip(),flush=False)
