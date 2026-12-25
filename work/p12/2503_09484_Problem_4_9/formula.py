# Checks c = (-1)^k (f(B)-f(A)), f(S)=|S|-sum of 2^deg v over v in S with all components of T-v even, |A| even, |B| odd
# (n=2k+3), against Theorem 4.1 (brute force over edge subsets) for all trees with odd n<=13.
import networkx as nx, itertools
from collections import Counter
def thm41(T):
    n=T.number_of_nodes(); E=list(T.edges()); k=(n-3)//2; c=0
    for m in range(1<<len(E)):
        G=nx.Graph(); G.add_nodes_from(T); G.add_edges_from(e for i,e in enumerate(E) if m>>i&1)
        t=[len(x) for x in nx.connected_components(G)]; odd=[x for x in t if x%2]
        if len(odd)!=1 or odd[0]<3: continue
        l=len(t)-1; c+=(-1)**(k-l)*2**l*odd[0]
    return c
def closed(T):
    col=nx.bipartite.color(T); A=[v for v in T if col[v]==0]; B=[v for v in T if col[v]]
    if len(A)%2: A,B=B,A
    def f(S):
        r=len(S)
        for v in S:
            H=T.copy(); H.remove_node(v)
            if all(len(x)%2==0 for x in nx.connected_components(H)): r-=2**T.degree(v)
        return r
    return (-1)**((len(T)-3)//2)*(f(B)-f(A))
if __name__=="__main__":
    for n in (3,5,7,9,11):
        q=0
        for T in nx.nonisomorphic_trees(n):
            assert thm41(T)==closed(T); q+=1
        print(n,q,"trees ok")
    T=nx.path_graph(range(1,21)); T.add_edges_from([(11,21),(12,22),(12,23)]); print("23-vertex tree",closed(T))
    # spiders with legs a,b,1,1 on n vertices, with a connected partition of every type (deg-4 vertex, odd n)
    for m in range(1,4):
        S=nx.path_graph(range(0,6*m+1)); nx.add_path(S,[0]+list(range(100,100+6*m-2))); S.add_edges_from([(0,200),(0,201)]); print("spider",m,closed(S))
