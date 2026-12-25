# Literal re-check from the definitions of arXiv:2601.19571 (Defs 2.4, 2.5, 2.7, 2.8, 2.10, 7.1), exact arithmetic.
import sympy as sp, networkx as nx
from networkx.algorithms.isomorphism import DiGraphMatcher
u=sp.symbols('u')
A=[[0,0,0,1],[0,0,0,1],[1,1,0,1],[1,1,1,0]]           # A[v][w] = arcs v->w
arcs=[(v,w) for v in range(4) for w in range(4) for _ in range(A[v][w])]
def derived(p,m,tau):
    N=p**m; V=[(v,g) for v in range(4) for g in range(N)]
    return V,[((s,g),(t,(g+tau)%N)) for s,t in arcs for g in range(N)]
for m in range(3):
  for tau in ([1] if m==0 else [1,3]):
    V,E=derived(2,m,tau); ix={v:i for i,v in enumerate(V)}
    M=sp.zeros(len(V))
    for s,t in E: M[ix[t],ix[s]]+=1                    # Lei-Mueller convention: (i,j) entry = arcs v_j -> v_i
    I=sp.eye(len(V))
    P=sp.Poly((I-u*M).det(method='berkowitz'),u); a=0
    while P.eval(1)==0: P=sp.Poly(sp.quo(P,sp.Poly(u-1,u)),u); a+=1   # ord_{u=1} det(1-uA)
    b=len(V)-(I-M).rank()                              # rank_Z coker(1-A)
    G=nx.DiGraph(); G.add_nodes_from((v,{'f':v[0]}) for v in V); G.add_edges_from(E)
    deck=list(DiGraphMatcher(G,G,node_match=lambda x,y:x['f']==y['f']).isomorphisms_iter())
    # cyclic?: some deck transformation has order p^m
    def order(s):
        k,c=1,dict(s)
        while any(c[v]!=v for v in V): c={v:s[c[v]] for v in V}; k+=1
        return k
    print(f"m={m} tau={tau} strongly_connected={nx.is_strongly_connected(G)} a={a} b={b} defect={a-b} |Deck|={len(deck)} maxorder={max(map(order,deck))}")
