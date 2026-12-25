import networkx as nx, itertools, random, sys
import numpy as np
random.seed(int(sys.argv[1]))
def digirth(n,adj):
    best=99
    for s in range(n):
        dist={s:0}; q=[s]
        for u in q:
            for v in adj[u]:
                if v==s: best=min(best,dist[u]+1)
                elif v not in dist: dist[v]=dist[u]+1; q.append(v)
    return best
def acyclic(nodes,adj):
    nodes=set(nodes); indeg={v:0 for v in nodes}
    for u in nodes:
        for v in adj[u]:
            if v in nodes: indeg[v]+=1
    q=[v for v in nodes if indeg[v]==0]; c=0
    while q:
        u=q.pop(); c+=1
        for v in adj[u]:
            if v in nodes:
                indeg[v]-=1
                if indeg[v]==0: q.append(v)
    return c==len(nodes)
def fvs(n,adj,cap):
    for k in range(0,cap+1):
        for S in itertools.combinations(range(n),k):
            if acyclic(set(range(n))-set(S),adj): return k
    return cap+1
def score(n,E,ori):
    adj=[[] for _ in range(n)]
    for (u,v),o in zip(E,ori):
        if o==2: continue
        if o: adj[u].append(v)
        else: adj[v].append(u)
    g=digirth(n,adj)
    if g<4 or g==99: return -99,g,None
    m=sum(1 for o in ori if o!=2); bound=(2*n+m)/(3*g)
    f=fvs(n,adj,int(bound)+1)
    return f-bound,g,f
def graphs():
    yield "octa",nx.octahedral_graph()
    yield "icosa",nx.icosahedral_graph()
    yield "cube",nx.cubical_graph()
    yield "dodeca",nx.dodecahedral_graph()
    from scipy.spatial import Delaunay
    for t in range(150):
        n=random.randint(8,14); P=np.random.rand(n,2); T=Delaunay(P)
        G=nx.Graph()
        for s in T.simplices:
            for a,b in itertools.combinations(s,2): G.add_edge(int(a),int(b))
        yield f"del{n}",G
best=-99
for name,G in graphs():
    G=nx.convert_node_labels_to_integers(G); n=G.number_of_nodes(); E=list(G.edges())
    for rest in range(4):
        ori=[random.randint(0,1) for _ in E]; cur,g,f=score(n,E,ori)
        for it in range(1500):
            i=random.randrange(len(E)); old=ori[i]; ori[i]=random.choice([x for x in (0,1,2) if x!=old])
            s,g2,f2=score(n,E,ori)
            if s>=cur or random.random()<0.05: cur,g,f=s,g2,f2
            else: ori[i]=old
            if cur>best: best=cur; print(name,n,len(E),"g",g,"fvs",f,"excess",round(cur,3),flush=True)
            if cur>1e-9: print("CE!!",name,E,ori,flush=True); sys.exit()
