import numpy as np, networkx as nx, random, itertools
def gap(G):
    n=G.number_of_nodes(); D=np.array(nx.floyd_warshall_numpy(G)); t=D.sum(1); s=1/np.sqrt(t)
    return np.linalg.eigvalsh(np.eye(n)-s[:,None]*D*s[None,:])[1]
def partitions(n,maxp=None):
    if maxp is None: maxp=n
    if n==0: yield []; return
    for p in range(min(n,maxp),0,-1):
        for r in partitions(n-p,p): yield [p]+r
random.seed(1)
for n in range(11,19):
    m=n//2; ref=gap(nx.complete_bipartite_graph(m,n-m))
    best=(9,None)
    for P in partitions(n):
        if len(P)<2: continue
        G=nx.complete_multipartite_graph(*P); g=gap(G)
        if g<best[0]-1e-12 and P!=[n-m,m]: best=(g,P)
    # local search: start from K_{m,n-m}, random edge flips, keep connected, simulated annealing-lite
    cur=nx.complete_bipartite_graph(m,n-m); cg=gap(cur); lb=(9,None)
    for it in range(3000):
        H=cur.copy(); u,v=random.sample(range(n),2)
        if H.has_edge(u,v): H.remove_edge(u,v)
        else: H.add_edge(u,v)
        if not nx.is_connected(H): continue
        g=gap(H)
        if g<lb[0] and not nx.is_isomorphic(H,nx.complete_bipartite_graph(m,n-m)): lb=(g,sorted(d for _,d in H.degree()))
        if g<cg+0.01*random.random(): cur,cg=H,g
    print(n,'Kmm',ref,'best multipartite other',best,'local best non-K',lb[0],flush=True)
