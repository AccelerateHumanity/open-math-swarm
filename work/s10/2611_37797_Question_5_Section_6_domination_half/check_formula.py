# brute-force check of the inclusion-exclusion formula behind support_search
import sys, itertools, random, networkx as nx
def dom(G):
    vs=list(G); n=len(vs); ix={v:i for i,v in enumerate(vs)}
    N=[(1<<i)|sum(1<<ix[u] for u in G[v]) for i,v in enumerate(vs)]; full=(1<<n)-1
    c=[0]*(n+1); cov=[0]*(1<<n)
    for S in range(1,1<<n):
        cov[S]=cov[S&(S-1)]|N[(S&-S).bit_length()-1]
        if cov[S]==full: c[bin(S).count('1')]+=1
    return c
def graph(w,joinsup=True):
    t=w.split(); H=nx.from_graph6_bytes(t[0].encode()); h=int(t[1]); G=nx.Graph(); G.add_nodes_from(range(h)); G.add_edges_from(H.edges()); s=[]; m=h
    for q in t[2:]:
        l,B=map(int,q.split(':')); v=m; m+=1; s.append(v); G.add_node(v)
        G.add_edges_from((v,i) for i in range(h) if B>>i&1)
        for _ in range(l): G.add_edge(v,m); m+=1
    if joinsup: G.add_edges_from(zip(s,s[1:]))
    return G
if __name__=="__main__":
    L=[l for f in sys.argv[1:] for l in open(f)]; random.seed(1); random.shuffle(L)
    for l in L[:150]:
        a,w=l.split('|',1); c=list(map(int,a.split()))[1:]
        d=dom(graph(w))
        while d[0]==0: d=d[1:]
        assert d==c,(w,c,d)
    print("ok",min(150,len(L)))
