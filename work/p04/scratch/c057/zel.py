# Problem 4 of arXiv:2606.02030: is the domatic number of L(G) >= delta(G)?  SAT on small graphs
import random,sys,time,networkx as nx
from pysat.solvers import Cadical153
def ok(G,k):
    E=[tuple(sorted(e)) for e in G.edges()];v={}
    for i,e in enumerate(E):
        for c in range(k): v[e,c]=i*k+c+1
    inc={x:[tuple(sorted(e)) for e in G.edges(x)] for x in G}
    with Cadical153() as s:
        for e in E:
            for c in range(k):
                for d in range(c): s.add_clause([-v[e,c],-v[e,d]])
                s.add_clause([v[f,c] for f in set(inc[e[0]])|set(inc[e[1]])])
        for c in range(k): s.add_clause([v[E[0],0]]) if c==0 else None
        return s.solve()
t0=time.time();n=0;cnt={}
from networkx.generators.atlas import graph_atlas_g
for G in graph_atlas_g():
    if G.number_of_edges() and nx.is_connected(G):
        d=min(dict(G.degree).values()); 
        if d>=3:
            n+=1
            if not ok(G,d): print("COUNTEREXAMPLE",d,sorted(G.edges()),flush=True)
print("atlas",n,flush=True)
R=random.Random(1)
while time.time()-t0<float(sys.argv[1]):
    d=R.randint(3,6); m=R.randint(d+2,14)
    ty=R.randint(0,2)
    if ty==0:
        if d*m%2: m+=1
        G=nx.random_regular_graph(d,m,seed=R.randrange(10**9))
    elif ty==1:
        # minimal min-degree d: remove edges greedily from random dense graph
        G=nx.gnp_random_graph(m,R.choice([.7,.9,1]),seed=R.randrange(10**9)); L=list(G.edges());R.shuffle(L)
        if min(dict(G.degree).values())<d: continue
        for a,b in L:
            if G.degree(a)>d and G.degree(b)>d: G.remove_edge(a,b)
    else:
        a=R.randint(d,8);b=R.randint(d,8);G=nx.complete_bipartite_graph(a,b);L=list(G.edges());R.shuffle(L)
        for x,y in L:
            if G.degree(x)>d and G.degree(y)>d: G.remove_edge(x,y)
    cnt[ty,d]=cnt.get((ty,d),0)+1
    if not ok(G,d): print("COUNTEREXAMPLE",ty,d,sorted(G.edges()),flush=True);break
print(cnt)
