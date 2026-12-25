# independent check of a 25-vertex counterexample to Conjecture 1.2 of arXiv:2606.27131
import networkx as nx, itertools
from pysat.solvers import Cadical153
S="0-1 2-3 4-5 6-7 7-8 9-0 10-11 10-4 9-12 3-13 14-8 15-11 16-17 0-16 3-16 18-1 4-19 17-15 12-14 20-17 2-15 12-6 1-2 13-20 5-21 22-14 21-23 10-23 13-22 6-24 19-18 5-20 24-22 11-7 23-18"
E=[tuple(sorted(map(int,e.split('-')))) for e in S.split()]; G=nx.Graph(E)
def sat3(E):
    E=list(E); v=lambda i,c:3*i+c+1; inc={}
    with Cadical153() as s:
        for i,(a,b) in enumerate(E):
            s.add_clause([v(i,c) for c in range(3)]); inc.setdefault(a,[]).append(i); inc.setdefault(b,[]).append(i)
        for l in inc.values():
            for i,j in itertools.combinations(l,2):
                for c in range(3): s.add_clause([-v(i,c),-v(j,c)])
        return s.solve()
def bt(E,seed=0): # second method: plain backtracking along a BFS edge order
    H=nx.Graph(E); order=[]; seen=set()
    for x in nx.bfs_tree(H,max(H,key=H.degree)):
        for y in H[x]:
            e=frozenset((x,y))
            if e not in seen: seen.add(e); order.append((x,y))
    us={x:set() for x in H}
    def go(k):
        if k==len(order): return True
        a,b=order[k]
        for c in range(3) if k>2 else [k]:
            if c not in us[a] and c not in us[b]:
                us[a].add(c);us[b].add(c)
                if go(k+1): return True
                us[a].remove(c);us[b].remove(c)
        return False
    return go(0)
print('n',len(G),'m',len(E),'degrees',nx.degree_histogram(G),'connected',nx.is_connected(G),'girth',nx.girth(G))
print('3-colourable (SAT, backtracking):',sat3(E),bt(E))
print('every G-e 3-colourable (SAT, bt):',all(sat3([f for f in E if f!=e]) for e in E),all(bt([f for f in E if f!=e]) for e in E))
two=[];three=[]
for k,L in((2,two),(3,three)):
    for F in itertools.combinations(E,k):
        H=G.copy();H.remove_edges_from(F);C=list(nx.connected_components(H))
        if len(C)==2 and all(len({a,b}&C[0])==1 for a,b in F) and min(map(len,C))>1: L.append([(len(c),sum(G.degree(x)==2 for x in c)) for c in C])
print('bridges',list(nx.bridges(G)),'2-edge-cuts, both shores >1:',two); print('3-edge-cuts, both shores >1 (size, #deg2 in shore):',three)
d2=[x for x in G if G.degree(x)==2]; print('deg2',d2,'independent',not any(G.has_edge(a,b) for a,b in itertools.combinations(d2,2)))
for t in itertools.combinations(d2,2):
    if G.has_edge(*t): continue
    H=G.copy();H.add_edge(*t);H.add_edges_from((25,x) for x in d2 if x not in t)
    cyc4=all(not(nx.number_connected_components(K)>1 and sum(K.subgraph(c).number_of_edges()>=len(c) for c in nx.connected_components(K))>1) for F in itertools.chain(*(itertools.combinations(H.edges,k) for k in(1,2,3))) for K in [nx.restricted_view(H,[],F)])
    print('completion +',t,'cubic',set(d for _,d in H.degree())=={3},'class2',not sat3(H.edges),'girth',nx.girth(H),'cyclically 4-edge-connected',cyc4)
