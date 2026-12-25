import networkx as nx, itertools
from networkx.generators.atlas import graph_atlas_g
from collections import defaultdict
atlas=graph_atlas_g()  # all graphs up to 7 vertices
def canon(g):
    return nx.weisfeiler_lehman_graph_hash(g)
for n in range(1,8):
    gs=[g for g in atlas if g.number_of_nodes()==n]
    for kind in ['vertex','edge']:
        groups=defaultdict(list)
        for g in gs:
            if kind=='edge':
                if g.number_of_edges()<4: continue
                deck=[]
                for e in g.edges():
                    h=g.copy(); h.remove_edge(*e); deck.append(h)
            else:
                if n<3: continue
                deck=[g.subgraph([u for u in g if u!=v]).copy() for v in g]
            key=tuple(sorted(canon(h) for h in deck))
            groups[key].append((g,deck))
        bad=0
        for key,lst in groups.items():
            for (g1,d1),(g2,d2) in itertools.combinations(lst,2):
                # check deck multiset equality exactly
                rem=list(d2); ok=True
                for h in d1:
                    for i,k in enumerate(rem):
                        if nx.is_isomorphic(h,k): rem.pop(i); break
                    else: ok=False;break
                if ok and not nx.is_isomorphic(g1,g2): bad+=1
        print(n,kind,len(gs),'counterexamples',bad)
