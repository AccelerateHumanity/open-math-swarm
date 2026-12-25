# Independent check from the definition: every partition of 25 is realised by a partition of the
# vertex set of the tree into connected blocks. Each realisation found is checked with networkx.
import networkx as nx, functools
G=nx.path_graph(range(1,23)); G.add_edges_from([(13,23),(13,24),(14,25)])
assert nx.is_tree(G) and len(G)==25 and max(d for _,d in G.degree)==4 and sum(d>=3 for _,d in G.degree)==2
def subs(v,S,k):
    "connected k-subsets of S containing v"
    out=set(); 
    def go(cur):
        if cur in out: return
        out.add(cur)
        if len(cur)<k:
            for u in cur:
                for w in G[u]:
                    if w in S and w not in cur: go(cur|{w})
    go(frozenset([v])); return [c for c in out if len(c)==k]
@functools.lru_cache(None)
def solve(S,l):
    if not S: return ()
    comps=[c for c in nx.connected_components(G.subgraph(S))]
    v=min(S)
    for k in sorted(set(l)):
        r=list(l); r.remove(k)
        for B in subs(v,S,k):
            t=solve(S-B,tuple(r))
            if t is not None: return (B,)+t
    return None
def parts(n,m):
    if n==0: yield (); return
    for i in range(min(n,m),0,-1):
        for p in parts(n-i,i): yield (i,)+p
c=0
for l in parts(25,25):
    s=solve(frozenset(G),l); assert s is not None,l
    assert sorted(map(len,s),reverse=True)==list(l) and set().union(*s)==set(G) and sum(map(len,s))==25
    assert all(nx.is_connected(G.subgraph(B)) for B in s); c+=1
print(c,"partitions of 25, all realised")
