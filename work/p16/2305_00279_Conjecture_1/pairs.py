import numpy as np, networkx as nx, itertools as it
def L1(G):
    return nx.laplacian_matrix(G).toarray().astype(float)
def L2(G):
    V=list(G);n=len(V);ix={v:i for i,v in enumerate(V)};A=nx.to_numpy_array(G)
    P={p:i for i,p in enumerate(it.combinations(range(n),2))}
    M=np.zeros((len(P),)*2)
    for (i,j),k in P.items():
        for a in range(n):
            if a!=j and A[i,a]: M[k,k]+=1; M[k,P[tuple(sorted((a,j)))]]-=1
            if a!=i and A[j,a]: M[k,k]+=1; M[k,P[tuple(sorted((a,i)))]]-=1
    return M
def isint(w): return np.abs(w-np.round(w)).max()<1e-6
def rep(name,G):
    if not nx.is_connected(G) or not nx.is_connected(nx.complement(G)): return
    w=np.linalg.eigvalsh(L1(G))
    if not isint(w): return
    w2=np.linalg.eigvalsh(L2(G))
    l=list(np.round(w2,5))
    for x in w: 
        k=min(range(len(l)),key=lambda t:abs(l[t]-x)); l.pop(k)
    print(name,G.number_of_nodes(),"L",[int(round(x)) for x in w][1:4],"..",int(round(w[-1])),"|pairs int:",isint(w2),"new min",l[:2],"max",l[-2:],flush=True)
if __name__=="__main__":
    C=nx.cartesian_product
    K=nx.complete_graph
    def sq(G,H): return nx.convert_node_labels_to_integers(C(G,H))
    rep("C6",nx.cycle_graph(6)); rep("prism",sq(K(3),K(2))); rep("K2xK13",sq(K(2),nx.star_graph(3)))
    rep("K2xK12",sq(K(2),nx.star_graph(2)))
    for a,b in [(3,3),(3,4),(4,4),(2,4),(2,5),(3,5),(5,5)]: rep(f"rook{a}{b}",sq(K(a),K(b)))
    rep("Q3",nx.hypercube_graph(3)); rep("Q4",nx.hypercube_graph(4)); rep("Q5",nx.hypercube_graph(5))
    rep("Pet",nx.petersen_graph())
    for n in (5,6,7): rep(f"T{n}",nx.line_graph(K(n)))
    rep("Desargues",nx.desargues_graph()); rep("Tutte8",nx.tutte_coxeter_graph()) if hasattr(nx,'tutte_coxeter_graph') else 0
    rep("K33-e.m.",nx.Graph([(i,3+j) for i in range(3) for j in range(3) if i!=j]))
    for m in (4,5,6): rep(f"crown{m}",nx.Graph([(i,m+j) for i in range(m) for j in range(m) if i!=j]))
    rep("Clebsch",nx.Graph([(a,a^x) for a in range(16) for x in (1,2,4,8,15)]))
    H=nx.Graph([(a,a^x) for a in range(16) for x in (1,2,4,8,3,12)]); rep("Cay16",H)
    rep("HoffmanSing",nx.hoffman_singleton_graph())
    S=nx.Graph(); 
    for a in it.product(range(4),repeat=2):
        for d in [(0,1),(1,0),(1,1),(0,3),(3,0),(3,3)]: S.add_edge(a,((a[0]+d[0])%4,(a[1]+d[1])%4))
    rep("Shrik",S)
    # weighted-type: blowups/ modules
    for G in list(nx.graph_atlas_g()): rep("atlas"+str(G.number_of_edges()),G) if G.number_of_nodes()>3 else 0
