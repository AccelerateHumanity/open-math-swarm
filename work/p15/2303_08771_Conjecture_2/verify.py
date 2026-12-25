"""Checks for the counterexample to Conjecture 2 of arXiv:2303.08771 (needs python-sat, networkx).
1. table of the 4 forests on a K5 block; 2. SAT check of the local gadget; 3. the 2d-colouring of Theorem 2 on random d-degenerate graphs."""
import itertools, random, networkx as nx
from pysat.solvers import Cadical153

def colour(G, c, same=()):
    """strongly woody c-colouring by SAT with lazy broken-cycle clauses; same = pairs of edges with equal colours"""
    E=[tuple(sorted(e)) for e in G.edges()]; idx={e:i for i,e in enumerate(E)}
    x=lambda e,a: idx[tuple(sorted(e))]*c+a+1
    s=Cadical153()
    for e in E:
        s.add_clause([x(e,a) for a in range(c)])
        for a,b in itertools.combinations(range(c),2): s.add_clause([-x(e,a),-x(e,b)])
    for e,f in same:
        for a in range(c): s.add_clause([-x(e,a),x(f,a)])
    while s.solve():
        m=set(v for v in s.get_model() if v>0)
        col={e:next(a for a in range(c) if x(e,a) in m) for e in E}
        bad=False
        for a in range(c):
            H=nx.Graph([e for e in E if col[e]==a])
            for u,v in E:
                if u in H and v in H:
                    K=H.copy()
                    if K.has_edge(u,v): K.remove_edge(u,v)
                    if nx.has_path(K,u,v):
                        p=nx.shortest_path(K,u,v); bad=True
                        for b in range(c): s.add_clause([-x(e,b) for e in zip(p,p[1:])])
        if not bad: return col
    return None

# ---- 1. colour i: every block vertex has exactly one edge of colour i to a vertex of smaller rank (u,w have rank -1)
def tables():
    import sys
    orders=list(itertools.permutations(range(5)))
    rnd=random.Random(1)
    T5=[(j,l) for j in range(5) for l in range(j)]
    # colour the 20 edges of the block (z_j u, z_j w, z_j z_l) with 4 spanning trees after identifying u and w
    while True:
        edges=[(j,'u') for j in range(5)]+[(j,'w') for j in range(5)]+T5
        rnd.shuffle(edges); F=[nx.Graph() for _ in range(4)]; col={}
        for f in F: f.add_nodes_from([0,1,2,3,4,'o'])
        ok=True
        for j,l in edges:
            t=l if l not in('u','w') else 'o'
            opts=[i for i in range(4) if not nx.has_path(F[i],j,t)]
            if not opts: ok=False;break
            i=rnd.choice(opts);F[i].add_edge(j,t);col[(j,l)]=i
        if ok: break
    rank=[nx.single_source_shortest_path_length(F[i],'o') for i in range(4)]
    return col,[[rank[i][j] for j in range(5)] for i in range(4)]
if __name__=="__main__":
    col,rank=tables()
    print("A (to u)",[col[j,'u'] for j in range(5)]); print("B (to w)",[col[j,'w'] for j in range(5)])
    print("T",[[0 if j==l else col[max(j,l),min(j,l)] for l in range(5)] for j in range(5)]); print("rank",rank)
    # ---- 2. local gadget for k: S0 (k), u, w with the same pattern on S0, clique K_{2k-3} joined to u and w
    for k in (3,4):
        G=nx.Graph(); same=[]
        for s in range(k): G.add_edge(('s',s),'u'); G.add_edge(('s',s),'w'); same.append(((('s',s),'u'),(('s',s),'w')))
        for j in range(2*k-3):
            G.add_edge(('z',j),'u'); G.add_edge(('z',j),'w')
            for l in range(j): G.add_edge(('z',j),('z',l))
        G2=nx.relabel_nodes(G,{v:i for i,v in enumerate(G)}); mp={v:i for i,v in enumerate(G)}
        same=[((mp[a],mp[b]),(mp[c],mp[d])) for (a,b),(c,d) in same]
        for c in range(3*k-5,3*k):
            print("k",k,"colours",c,"gadget colourable:",colour(G2,c,same) is not None,flush=True)
    # ---- 3. the colouring of Theorem 2 with 2d colours, on random d-degenerate graphs
    rnd=random.Random(5)
    for d in range(1,7):
        for t in range(200):
            n=rnd.randint(d+2,30); w=rnd.randint(d,n); arc={}; depth=[[0]*d for _ in range(n)]; col={}
            for v in range(n):
                P=range(max(0,v-w),v); S=sorted(rnd.sample(P,min(d,len(P))))
                for s in S:
                    bad={arc[v,q] for q in S if q<s}|{arc[q,s] for q in S if (q,s) in arc}
                    i=min(i for i in range(d) if i not in bad)
                    arc[v,s]=i; depth[v][i]=depth[s][i]+1; col[v,s]=(i,depth[v][i]%2)
            for a in set(col.values()):
                C=nx.Graph([e for e in col if col[e]==a]); assert nx.is_forest(C)
                for K in nx.connected_components(C):
                    assert sum((x,y) in col for x in K for y in K)==len(K)-1
    print("Theorem 2: 1200 random d-degenerate graphs ok (all components induced trees)")
