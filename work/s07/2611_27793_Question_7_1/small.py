# Spanning case n=|V(H)|: families of complements with all pairwise unions inside a copy of J (J = complement of H).
# Tabu-style local search for a family larger than 2^{e(J)} = 2^{C(n,2)-e(H)}. Heuristic: finding nothing proves nothing.
import itertools, random, sys, time
import networkx as nx, numpy as np
def run(name,J,secs):
    n=J.number_of_nodes(); E={e:i for i,e in enumerate(itertools.combinations(range(n),2))}; N=len(E)
    masks=set()
    for p in itertools.permutations(range(n)):
        m=0
        for a,b in J.edges(): m|=1<<E[tuple(sorted((p[a],p[b])))]
        masks.add(m)
    ok=np.zeros(1<<N,bool); 
    for m in masks: ok[m]=True
    idx=np.arange(1<<N)
    for i in range(N):              # close downwards
        lo=idx[(idx>>i)&1==0]; ok[lo]|=ok[lo|(1<<i)]
    V=np.nonzero(ok)[0]; target=2**J.number_of_edges()
    sizes=np.array([bin(v).count("1") for v in V]); best=0; t=time.time(); rng=np.random.default_rng(1)
    while time.time()-t<secs:
        conf=np.zeros(len(V),int); inn=np.zeros(len(V),bool); tabu=np.zeros(len(V),int); w=rng.uniform(0,1.5)
        # greedy start biased to few edges, then swaps adding a vertex with fewest conflicts
        for it in range(6*target):
            score=conf*100+ w*sizes+rng.random(len(V)); score[inn]=1e9; score[tabu>it]=1e9
            v=int(np.argmin(score))
            if score[v]>=1e9: continue
            bad=~ok[V|V[v]]
            out=np.nonzero(bad&inn)[0]
            for u in out:
                inn[u]=False; conf-=~ok[V|V[u]]; tabu[u]=it+rng.integers(5,30)
            inn[v]=True; conf+=bad
            if inn.sum()>best: best=int(inn.sum())
            if best>target or time.time()-t>secs: break
        if best>target: break
    print(name,"n",n,"vertices",len(V),"best",best,"canonical",target,flush=True)
s=int(sys.argv[1])
run("H=C4",nx.complement(nx.cycle_graph(4)),5)
run("H=C5",nx.cycle_graph(5),20)
C=nx.cycle_graph(4); C.add_node(4); run("H=C4 on 5 vertices",nx.complement(C),s)
run("H=prism",nx.cycle_graph(6),s)
run("H=K33",nx.disjoint_union(nx.cycle_graph(3),nx.cycle_graph(3)),s)
run("H=octahedron",nx.Graph([(0,1),(2,3),(4,5)]),s)
run("H=C6",nx.circular_ladder_graph(3),2*s)
C=nx.cycle_graph(4); C.add_nodes_from([4,5]); run("H=C4 on 6 vertices",nx.complement(C),4*s)
