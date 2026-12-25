# Exhaustive check on small theta graphs: N equal ears of length L, t colours.
# P(w): equal colours occur only at positions congruent mod 3.
# For every colouring (multiset of ear words) decide P-connectedness, using ALL simple paths (networkx).
import itertools, networkx as nx, sys
def P(w):
    r={}
    return all(r.setdefault(c,i%3)==i%3 for i,c in enumerate(w))
def run(N,L,t):
    G=nx.Graph(); eid={}
    v=lambda e,i: 's' if i==0 else 't' if i==L else (e,i)
    for e in range(N):
        for i in range(L):
            G.add_edge(v(e,i),v(e,i+1)); eid[frozenset((v(e,i),v(e,i+1)))]=(e,i)
    pairs=[]
    for a,b in itertools.combinations(G,2):
        pairs.append([[eid[frozenset(x)] for x in zip(p,p[1:])] for p in nx.all_simple_paths(G,a,b)])
    pairs.sort(key=len)
    good=0; goodrep=0; ex=None
    for ws in itertools.combinations_with_replacement(itertools.product(range(t),repeat=L),N):
        if all(any(P([ws[e][i] for e,i in p]) for p in ps) for ps in pairs):
            good+=1
            if len(set(ws))<N: goodrep+=1; ex=ws
    return good,goodrep,ex
for N,L,t in [(3,2,1),(3,3,2),(3,4,2),(3,5,2),(4,4,2),(3,3,3),(3,4,3),(3,6,2)]:
    print("ears",N,"length",L,"colours",t,"-> good colourings, good with two equal ears, example:",run(N,L,t),flush=True)
