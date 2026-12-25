"""Test: every connected graph with all degrees even has a strong majority 3-edge-colouring.
Random and structured small even graphs, SAT per graph. Reports UNSAT ones."""
import random, itertools, sys, time
import networkx as nx
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def colourable(G,k=3):
    E=[tuple(sorted(e)) for e in G.edges()]; idx={e:i for i,e in enumerate(E)}
    v=lambda e,c: idx[e]*k+c+1
    top=len(E)*k; s=Cadical153()
    for e in E:
        s.add_clause([v(e,c) for c in range(k)])
        for a,b in itertools.combinations(range(k),2): s.add_clause([-v(e,a),-v(e,b)])
    for (x,y) in E:
        N=[tuple(sorted((x,z))) for z in G[x] if z!=y]+[tuple(sorted((y,z))) for z in G[y] if z!=x]
        b=(G.degree(x)+G.degree(y))//2-1
        for c in range(k):
            cnf=CardEnc.atmost([v(f,c) for f in N],bound=b,top_id=top,encoding=EncType.seqcounter)
            top=max(top,cnf.nv)
            for cl in cnf.clauses: s.add_clause(cl)
    r=s.solve(); s.delete(); return r
def rand_even(n,p,rng):
    G=nx.gnp_random_graph(n,p,seed=rng.randrange(10**9))
    odd=[v for v in G if G.degree(v)%2]
    rng.shuffle(odd)
    for a,b in zip(odd[::2],odd[1::2]):
        if G.has_edge(a,b): G.remove_edge(a,b)
        else: G.add_edge(a,b)
    G.remove_nodes_from([v for v in list(G) if G.degree(v)==0]); return G
if __name__=="__main__":
    rng=random.Random(1); T=time.time(); cnt=0; bad=0
    for H in nx.graph_atlas_g():
        if H.number_of_edges() and all(d%2==0 for _,d in H.degree()):
            cnt+=1
            if not colourable(H): bad+=1; print("UNSAT atlas",sorted(H.edges()))
    print("atlas",cnt,bad,flush=True)
    while time.time()-T<float(sys.argv[1]):
        m=rng.random()
        if m<.4:
            n=rng.randint(6,16); G=nx.random_regular_graph(4,n,seed=rng.randrange(10**9))
        elif m<.8: G=rand_even(rng.randint(7,14),rng.uniform(.15,.8),rng)
        else: # 4-regular subdivided
            G=nx.random_regular_graph(4,rng.randint(5,9),seed=rng.randrange(10**9))
            nxt=100
            for (a,b) in list(G.edges()):
                if rng.random()<.3:
                    G.remove_edge(a,b); G.add_edge(a,nxt); G.add_edge(nxt,b); nxt+=1
        if G.number_of_edges()==0: continue
        cnt+=1
        if not colourable(G): bad+=1; print("UNSAT",sorted(G.edges()),sorted(d for _,d in G.degree()),flush=True)
        if bad>15: break
    print("total",cnt,"bad",bad)
