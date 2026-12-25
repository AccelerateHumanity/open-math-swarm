# Sanity checks: the counting lemma on random sets, and the random-labelling argument on small graphs (m = 20, s = 1).
import random, networkx as nx
random.seed(1)
for _ in range(3000):
    t=random.randint(1,14); S=random.sample(range(1,random.choice([t+1,2*t+2,60+t])),t)
    if random.random()<.3: S=list(range(1,t+1))
    A,B=random.randint(0,30),random.randint(0,30); T=set(S)
    c=sum((a+b+A-B) in T for a in S for b in S)
    assert 4*c<=3*t*t+1
print("counting lemma ok")
def test(G,m,trials=2000):
    n=G.number_of_nodes(); E=list(G.edges()); q=len(E); v=min(G,key=G.degree)
    star=[j for j,e in enumerate(E) if v in e]; d=len(star); N=m*q
    fixed={}
    for i,j in enumerate(star):
        fixed[(0,j)]=2*i+1 if i<d-1 else 3*d-2
        fixed[(1,j)]=2*i+2 if i<d-1 else 2*d-1
    assert len(set(fixed.values()))==2*d and max(fixed.values())<=N
    free=[(c,j) for c in range(m) for j in range(q) if (c,j) not in fixed]
    rest=[x for x in range(1,N+1) if x not in set(fixed.values())]
    good=ties=0
    for _ in range(trials):
        random.shuffle(rest); f=dict(fixed); f.update(zip(free,rest))
        s={(c,x):0 for c in range(m) for x in G}
        for (c,j),l in f.items():
            for x in E[j]: s[c,x]+=l
        assert s[0,v]==s[1,v]
        k=sum(s[c,a]==s[c,b] for c in range(m) for a,b in E); ties+=k
        if k==0: good+=1; assert len(set(s.values()))<=m*n-1
    return good/trials, ties/trials
for name,G in [("K3",nx.complete_graph(3)),("K4",nx.complete_graph(4)),("K4-e",nx.Graph([(0,1),(1,2),(2,3),(3,0),(0,2)])),("K6",nx.complete_graph(6)),("K2,5",nx.complete_bipartite_graph(2,5)),("wheel7",nx.wheel_graph(7)),("Petersen",nx.petersen_graph())]:
    print(name,"fraction good, mean ties:",test(G,20))
