import random, networkx as nx, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def build(seed):
    R=random.Random(seed)
    k=R.choice([4,6,8,10,12])
    M=nx.random_regular_graph(3,k,seed=R.randrange(10**9))
    G=nx.Graph(); cnt=[0]
    def nv():
        cnt[0]+=1; return cnt[0]-1
    port={}
    for v in M.nodes():
        if R.random()<0.15: # K4-like? use triangle anyway
            pass
        t=[nv(),nv(),nv()]; G.add_edges_from([(t[0],t[1]),(t[1],t[2]),(t[0],t[2])])
        port[v]=list(t)
    for (u,v) in M.edges():
        a=port[u].pop(); b=port[v].pop()
        cur=a
        L=R.choice([0,0,1,1,2,3])
        for _ in range(L):
            if R.random()<0.5:
                x=nv(); G.add_edge(cur,x); cur=x
            else:
                c,p,q,d=nv(),nv(),nv(),nv(); G.add_edges_from([(c,p),(c,q),(p,q),(p,d),(q,d)]); G.add_edge(cur,c); cur=d
        if R.random()<0.1 and L>0: # cut edge: leave dangling (subcubic)
            continue
        G.add_edge(cur,b)
    return G
def colorable(G):
    nodes=list(G.nodes()); idx={v:i for i,v in enumerate(nodes)}
    var=lambda v,c: idx[v]*5+c+1
    D=dict(nx.all_pairs_shortest_path_length(G,cutoff=2))
    s=Cadical153()
    for v in nodes: s.add_clause([var(v,c) for c in range(5)])
    for u in nodes:
        for w,d in D[u].items():
            if idx[w]<=idx[u]: continue
            if d==1: s.add_clause([-var(u,0),-var(w,0)])
            for c in range(1,5): s.add_clause([-var(u,c),-var(w,c)])
    return s.solve()
bad=0
for seed in range(int(sys.argv[1]),int(sys.argv[2])):
    G=build(seed)
    if not all(d<=3 for _,d in G.degree()): print("deg err");continue
    if not colorable(G):
        print("FAIL",seed,G.number_of_nodes(),nx.to_graph6_bytes(G)); bad+=1
print("done bad",bad)
