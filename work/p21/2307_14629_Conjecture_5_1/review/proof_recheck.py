"""Independent recheck of the k=1 argument (does not use solution.lean or verify.py)."""
import networkx as nx, numpy as np, sympy as sp
from itertools import combinations
from collections import defaultdict
lam=lambda G: float(np.linalg.eigvalsh(nx.to_numpy_array(G))[-1])

def has_pm(adj, S):            # adj: list of bitmasks, S: bitmask of vertices
    if not S: return True
    v=(S&-S).bit_length()-1; S&=S-1; c=adj[v]&S
    while c:
        w=c&-c; c^=w
        if has_pm(adj,S^w): return True
    return False
def contains_spanning_F(G):    # hub = universal vertex, rest perfectly matched
    n=G.number_of_nodes(); full=(1<<n)-1
    adj=[sum(1<<w for w in G[v]) for v in range(n)]
    return any(adj[u]==full^(1<<u) and has_pm(adj,full^(1<<u)) for u in range(n))

# 0. The criterion above against a generic subgraph search, all graphs on 5 and 7 vertices
def friendship(s):
    F=nx.Graph()
    for i in range(s): F.add_edges_from([(0,2*i+1),(0,2*i+2),(2*i+1,2*i+2)])
    return F
atlas=[nx.convert_node_labels_to_integers(G) for G in nx.graph_atlas_g()]
for s in (2,3):
    F=friendship(s); L=[G for G in atlas if len(G)==2*s+1]
    for G in L:
        gen=G.size()>=F.size() and nx.algorithms.isomorphism.GraphMatcher(G,F).subgraph_is_monomorphic()
        assert gen==contains_spanning_F(G)
    print("criterion ok, n =",2*s+1,"graphs:",len(L))

# 1. n=7 completely
free=[G for G in atlas if len(G)==7 and not contains_spanning_F(G)]
ex=max(G.size() for G in free); EX=[G for G in free if G.size()==ex]
sm=max(map(lam,free)); SP=[G for G in free if lam(G)>sm-1e-9]
print("n=7 ex",ex,"|EX|",len(EX),"lam(EX)",[round(lam(G),4) for G in EX],
      "spex",round(sm,4),"SPEX degrees",[sorted(d for _,d in G.degree()) for G in SP])

# 2. n=9,11: every graph with at most s+1 missing edges, up to isomorphism
def grow(n,limit):
    level=[nx.empty_graph(n)]; yield level
    for _ in range(limit):
        cls=defaultdict(list)
        for H in level:
            for e in nx.non_edges(H):
                K=H.copy(); K.add_edge(*e)
                key=nx.weisfeiler_lehman_graph_hash(K)
                if not any(nx.is_isomorphic(K,J) for J in cls[key]): cls[key].append(K)
        level=[K for c in cls.values() for K in c]; yield level
for s in (4,5):
    n=2*s+1
    for miss,level in enumerate(grow(n,s+1)):
        fr=[G for G in map(nx.complement,level) if not contains_spanning_F(G)]
        if miss<=s: assert not fr
        else:
            assert fr and n*(n-1)//2-miss==2*s*s-1
            print("n",n,"ex",2*s*s-1,"|EX|",len(fr),"max lam(EX)",round(max(map(lam,fr)),5),"max deg",max(d for G in fr for _,d in G.degree()))
    P=nx.complete_graph(n-1); P.add_edge(0,n-1); assert not contains_spanning_F(P)
    print("   pendant lam",round(lam(P),5),"> n-2 =",n-2)

# 3. pairing lemma, all sets of 2s-2 forbidden pairs (fewer pairs is weaker); 2s-1 is sharp
for s in (1,2,3,4):
    V=2*s; pairs=list(combinations(range(V),2)); cnt=0
    for E in combinations(pairs,2*s-2):
        adj=[((1<<V)-1)^(1<<v) for v in range(V)]
        for a,b in E: adj[a]^=1<<b; adj[b]^=1<<a
        assert has_pm(adj,(1<<V)-1); cnt+=1
    print("pairing ok 2s =",V,"sets",cnt)

# 4. eigenvector and cubic
mu,m=sp.symbols('mu m'); c=mu**2*(mu-m+1)-(mu-m+1)-m*mu
v1=mu-m+1; v0=v1/mu
assert sp.simplify(v1-mu*v0)==0 and sp.simplify(v1+(m-1)-mu)==0
assert sp.simplify(mu*(v0+m-mu*v1)+c)==0
print("cubic at m:",sp.expand(c.subs(mu,m)),"at m+1:",sp.expand(c.subs(mu,m+1)))
s=sp.symbols('s'); n=2*s+1
print("error term:",sp.expand(2*s**2-1-(n**2/2-n)))
