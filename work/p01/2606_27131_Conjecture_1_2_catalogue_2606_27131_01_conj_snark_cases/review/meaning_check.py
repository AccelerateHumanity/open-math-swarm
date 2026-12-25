"""Independent check of the order-25 graph, read directly from solution.lean (eu, ev, mask)."""
import re, sys, itertools, networkx as nx
from pysat.solvers import Cadical153
src=open(sys.argv[1]).read()
def arr(n): return [int(t) for t in re.search(r'def %s .*?!\[(.*?)\]'%n,src,re.S).group(1).replace('\n',' ').split(',')]
eu,ev,mask=arr('eu'),arr('ev'),arr('mask')
E=[tuple(sorted(e)) for e in zip(eu,ev)]
G=nx.Graph(E)
M={(a,b) for a in range(25) for b in range(a+1,25) if mask[a]>>b&1}
print('mask==edges',M==set(E),'symmetric',all((mask[a]>>b&1)==(mask[b]>>a&1) for a in range(25) for b in range(25)))
W=nx.Graph([tuple(map(int,t.split('-'))) for t in """0-1 2-3 4-5 6-7 7-8 9-0 10-11 10-4 9-12 3-13 14-8 15-11 16-17 0-16 3-16 18-1 4-19 17-15
12-14 20-17 2-15 12-6 1-2 13-20 5-21 22-14 21-23 10-23 13-22 6-24 19-18 5-20 24-22 11-7 23-18""".split()])
print('isomorphic to write-up',nx.is_isomorphic(G,W))
def col(G,k):
    es=[frozenset(e) for e in G.edges()]; v=lambda i,c:i*k+c+1
    s=Cadical153()
    for i in range(len(es)): s.add_clause([v(i,c) for c in range(k)])
    for i,j in itertools.combinations(range(len(es)),2):
        if es[i]&es[j]:
            for c in range(k): s.add_clause([-v(i,c),-v(j,c)])
    return s.solve()
d=dict(G.degree()); T=[v for v in G if d[v]==2]
print('n,m',len(G),G.size(),'connected',nx.is_connected(G),'girth',nx.girth(G),'deg2',T,'maxdeg',max(d.values()))
print('3col',col(G,3),'4col',col(G,4),'all G-e 3col',all(col(nx.Graph([f for f in E if f!=e]),3) for e in E))
# small cuts: removal of 1,2,3 edges disconnecting; list shores
cuts={1:set(),2:set(),3:set()}
for k in (1,2,3):
    for F in itertools.combinations(E,k):
        H=G.copy(); H.remove_edges_from(F)
        cc=list(nx.connected_components(H))
        if len(cc)>1:
            for r in range(1,len(cc)):
                for S in itertools.combinations(cc,r):
                    S=frozenset().union(*S)
                    b=sum((u in S)!=(v in S) for u,v in E)
                    if b==k: cuts[k].add(S)
print('cut1 sizes',sorted(map(len,cuts[1])),'cut2 sizes',sorted({len(S) for S in cuts[2]}))
print('cut3 shores without deg-2 vertex: sizes',sorted({len(S) for S in cuts[3] if not S&set(T)}))
# consistency with Theorem 1.1(d): snark of order 26 containing X as S-v-(one edge)
def snark(S):
    if any(x!=3 for _,x in S.degree()) or nx.girth(S)<4 or col(S,3) or not nx.is_connected(S): return False
    ES=list(S.edges())
    for k in (1,2,3):
        for F in itertools.combinations(ES,k):
            H=S.copy(); H.remove_edges_from(F)
            if sum(H.subgraph(c).size()>=len(c) for c in nx.connected_components(H))>1: return False
    return True
for e in itertools.combinations(T,2):
    if G.has_edge(*e): continue
    S=G.copy(); S.add_edge(*e); S.add_edges_from((25,t) for t in T if t not in e)
    print('completion',e,'snark',snark(S))
