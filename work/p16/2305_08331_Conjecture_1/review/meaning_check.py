"""Independent check of the graph in solution.lean against the definitions of arXiv:2305.08331.
Reads par, nxt, X, Y from the Lean file; shares no code with the author's scripts."""
import re, os, sys
from fractions import Fraction
from itertools import combinations
import networkx as nx
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','solution.lean')).read()
def vec(name):
    s=re.search(r'def '+name+r' :[^\n]*:=\s*!\[(.*?)\]',src,re.S).group(1)
    return [None if t.strip()=='none' else int(t.replace('some','')) for t in s.split(',')]
par,nxt,X,Y=map(vec,('par','nxt','X','Y'))
n=len(par); assert n==len(nxt)==len(X)==len(Y)==32
T=nx.Graph((v,par[v]) for v in range(1,n)); T.add_nodes_from(range(n))
C=nx.Graph((v,w) for v,w in enumerate(nxt) if w is not None)
H=nx.compose(T,C)
leaves={v for v in T if T.degree(v)==1}
print('tree',nx.is_tree(T),'nonleaf degrees',sorted({T.degree(v) for v in T if v not in leaves}))
print('C is one cycle on exactly the leaves',set(C)==leaves and nx.is_connected(C) and all(d==2 for _,d in C.degree()),len(leaves))
print('T,C edge-disjoint',not any(T.has_edge(*e) for e in C.edges()))
print('n,e',H.number_of_nodes(),H.number_of_edges(),'bound',Fraction(8,5)*(n-1),'violated',H.number_of_edges()>Fraction(8,5)*(n-1))
print('planar',nx.check_planarity(H)[0],'connectivity',nx.node_connectivity(H))
# 6-cycles by vertex subsets reached from paths: count closed simple walks
def cycles(G,k):
    c=0
    def go(p):
        nonlocal c
        if len(p)==k: c+= p[0] in G[p[-1]]; return
        for w in G[p[-1]]:
            if w>p[0] and w not in p: go(p+[w])
    for v in G: go([v])
    return c//2
print('cycles 3..8',[cycles(H,k) for k in range(3,9)])
m=nx.algorithms.isomorphism.GraphMatcher(H,nx.cycle_graph(6))
print('C6 as (non-induced) subgraph',m.subgraph_is_monomorphic())
# drawing: exact
o=lambda a,b,c:(X[b]-X[a])*(Y[c]-Y[a])-(Y[b]-Y[a])*(X[c]-X[a])
bad=0
for (a,b),(c,d) in combinations(H.edges(),2):
    if {a,b}&{c,d}: 
        s=({a,b}&{c,d}).pop(); u=({a,b}-{s}).pop(); w=({c,d}-{s}).pop(); bad+= o(s,u,w)==0
    else: bad+= o(a,b,c)*o(a,b,d)<=0 and o(c,d,a)*o(c,d,b)<=0
print('bad edge pairs in straight-line drawing',bad)
