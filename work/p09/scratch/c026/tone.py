# 2605.24571 Conj 2.2: 2-tone edge 8-colourings of random and all small cubic graphs by SAT
import networkx as nx,itertools,random,sys,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
def ok(G,k):
    E=[tuple(sorted(e)) for e in G.edges()];m=len(E)
    x=lambda e,c:e*k+c+1
    s=Cadical153();top=m*k
    for e in range(m):
        for T in itertools.combinations(range(k),k-1): s.add_clause([x(e,c) for c in T])
    for a in range(m):
        for b in range(a):
            A,B=E[a],E[b]
            if set(A)&set(B):
                for c in range(k): s.add_clause([-x(a,c),-x(b,c)])
            elif any(G.has_edge(u,v) for u in A for v in B):
                for c in range(k):
                    for d in range(c): s.add_clause([-x(a,c),-x(b,c),-x(a,d),-x(b,d)])
    # at most two: wlog not needed (extra labels only hurt)
    # break symmetry at vertex 0
    i0=[i for i,e in enumerate(E) if 0 in e]
    for j,i in enumerate(i0): s.add_clause([x(i,2*j)]);s.add_clause([x(i,2*j+1)])
    r=s.solve();s.delete();return r
print('K4',ok(nx.complete_graph(4),8),ok(nx.complete_graph(4),9))
print('Petersen',ok(nx.petersen_graph(),8),'K33',ok(nx.complete_bipartite_graph(3,3),8))
random.seed(3);t0=time.time()
for n in range(6,25,2):
    seen=set();cnt=bad=0;t1=time.time()
    while time.time()-t1<45:
        G=nx.random_regular_graph(3,n,seed=random.randrange(10**9))
        if any(len(c)==4 for c in nx.connected_components(G)):continue
        h=nx.weisfeiler_lehman_graph_hash(G,iterations=1) if 0 else tuple(sorted(tuple(sorted(nx.single_source_shortest_path_length(G,v).values())) for v in G)),nx.triangles(G).__repr__() if 0 else sum(nx.triangles(G).values()),round(sum(x**6 for x in map(float,nx.adjacency_spectrum(G).real)),2)
        if h in seen:
            if n<12 and time.time()-t1>10:break
            continue
        seen.add(h);cnt+=1
        if not ok(G,8):bad+=1;print('BAD',n,sorted(G.edges()),flush=True)
    print(n,cnt,bad,flush=True)
for name,G in dict(heawood=nx.heawood_graph(),pappus=nx.pappus_graph(),mk=nx.moebius_kantor_graph(),desargues=nx.desargues_graph(),dod=nx.dodecahedral_graph(),cox=nx.LCF_graph(24,[12,7,-7],8),tc=nx.tutte_graph()).items():print(name,ok(nx.convert_node_labels_to_integers(G),8))
