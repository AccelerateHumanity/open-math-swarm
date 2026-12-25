"""Literal, independent implementation of the paper's Definitions 2.1 and 2.3 (as in Swarm.mob):
general position is tested on explicitly listed shortest paths; mobility by search over sets.
For every graph of order 1..7 (networkx atlas, disconnected ones included) we list the
largest graphs with mob = 2 and compare them with T(n,3)."""
import itertools
import networkx as nx
def shortest_path_masks(G):
    out=set()
    for u in G:
        for v in nx.node_connected_component(G,u):
            if u<=v:
                for p in nx.all_shortest_paths(G,u,v): out.add(sum(1<<x for x in p))
    return [m for m in out if not any(m!=k and m&k==m for k in out)]
def mob(G):
    n=len(G); P=shortest_path_masks(G); full=(1<<n)-1
    gp=[all(bin(S&m).count("1")<=2 for m in P) for S in range(1<<n)]
    seen=set(); best=None
    for S0 in range(1<<n):
        if not gp[S0] or S0 in seen: continue
        st=[S0]; seen.add(S0); cov=0
        while st:
            S=st.pop(); cov|=S
            for u in range(n):
                if S>>u&1:
                    for w in G[u]:
                        if not S>>w&1:
                            R=S&~(1<<u)|1<<w
                            if gp[R] and R not in seen: seen.add(R); st.append(R)
        if cov==full: best=max(best or 0,bin(S0).count("1"))
    return best          # None = no mobile set at all
def T(n):
    G=nx.empty_graph(n); G.add_edges_from((i,j) for i in range(n) for j in range(i) if i%3!=j%3); return G
res={}; none=0; disc2={}
for G in nx.graph_atlas_g():
    n=len(G)
    if n==0: continue
    m=mob(G)
    if m is None: none+=1
    if m==2:
        res.setdefault(n,[]).append(G)
        if not nx.is_connected(G): disc2[n]=disc2.get(n,0)+1
print("graphs without any mobile set:",none)
print("disconnected graphs with mob=2, by order:",disc2)
for n,L in sorted(res.items()):
    e=max(G.number_of_edges() for G in L); M=[G for G in L if G.number_of_edges()==e]
    print(n,"mob=2:",len(L),"max size",e,"extremal graphs",len(M),"t(n,3)",T(n).number_of_edges(),
          "mob T(n,3)",mob(T(n)),"extremal is T(n,3):",len(M)==1 and nx.is_isomorphic(M[0],T(n)))
