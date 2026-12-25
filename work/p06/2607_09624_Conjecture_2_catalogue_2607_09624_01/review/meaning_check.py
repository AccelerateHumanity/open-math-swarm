"""Independent check of the meaning of Conjecture 2: brute force over vertex subsets.
Counts vertex sets S with G[S] isomorphic to C_{2k+1} (connected and 2-regular)."""
import itertools, networkx as nx
def h(k,n):
    s=n-k-1
    if s<k: return 0
    q,r=divmod(s,k); return (q+1)**r*q**(k-r)
def h_brute(k,n):
    b=0
    def rec(i,s,p):
        nonlocal b
        if i==1:
            if s>0: b=max(b,p*s)
            return
        for x in range(1,s): rec(i-1,s-x,p*x)
    rec(k,n-k-1,1); return b
def count(G,m):
    A={v:set(G[v]) for v in G}; c=0
    for S in itertools.combinations(G,m):
        T=set(S)
        if all(len(A[v]&T)==2 for v in S) and nx.is_connected(G.subgraph(S)): c+=1
    return c
def build(xs,extra=True):
    k=len(xs);G=nx.Graph([(('H',0),('H',k))])
    for i,x in enumerate(xs,1):
        for j in range(x): G.add_edges_from([(('H',i-1),(i,j)),(('H',i),(i,j))])
    if extra: G.add_edges_from([('w',u) for u in (('H',0),('H',k),(1,0),(k,0))])
    return G
if __name__=="__main__":
    assert all(h(k,n)==h_brute(k,n) for k in (3,4) for n in range(2,22))
    E="12 23 14 34 45 06 26 37 67 08 58 78 09 19 59".split()
    G=nx.Graph([tuple(e) for e in E]); print("10-vertex",G.number_of_nodes(),nx.check_planarity(G)[0],count(G,7),"h=",h(3,10))
    for xs in [(3,3,3),(4,3,3),(4,3,4),(4,4,4),(5,4,5),(3,3,3,3)]:
        k=len(xs);G=build(xs);n=len(G);B=build(xs,False)
        print(xs,"n",n,nx.check_planarity(G)[0],"count",count(G,2*k+1),"h",h(k,n),"| plain blow-up",len(B),count(B,2*k+1),h(k,len(B)))
