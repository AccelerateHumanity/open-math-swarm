"""Checks (1) the conjecture on all graphs of order 4..7 (networkx atlas), also disconnected ones;
(2) the local lemma Q and the edge bound on random graphs of order 6..12 that contain a K4."""
import itertools, random, sys
import networkx as nx
from collections import deque
INF=99
def dist(G):
    n=len(G); d=[[INF]*n for _ in range(n)]
    for u,r in nx.all_pairs_shortest_path_length(G):
        for v,x in r.items(): d[u][v]=x
    return d
def gp(S,d):
    for x,y,z in itertools.permutations(S,3):
        if x<z and d[x][z]<INF and d[x][y]+d[y][z]==d[x][z]: return False
    return True
def reach(G,d,S0):
    seen={S0}; q=deque([S0]); cov=set(S0)
    while q:
        S=q.popleft()
        for u in S:
            for w in G[u]:
                if w not in S:
                    T=(S-{u})|{w}
                    if T not in seen and gp(T,d): seen.add(T); q.append(T); cov|=T
    return cov,seen
def mob(G):
    n=len(G); d=dist(G)
    for k in range(n,0,-1):
        done=set()
        for S in itertools.combinations(range(n),k):
            S=frozenset(S)
            if S in done or not gp(S,d): continue
            c,s=reach(G,d,S); done|=s
            if len(c)==n: return k
def t(n): return sum(1 for i in range(n) for j in range(i) if (i-j)%3)
def T(n):
    G=nx.empty_graph(n); G.add_edges_from((i,j) for i in range(n) for j in range(i) if (i-j)%3); return G
best={}
for G in nx.graph_atlas_g():
    n=len(G)
    if n<3: continue
    G=nx.convert_node_labels_to_integers(G)
    if G.number_of_edges()>=t(n)-1 and mob(G)==2: best.setdefault(n,[]).append((G.number_of_edges(),nx.is_isomorphic(G,T(n))))
for n in sorted(best): print(n,"t(n,3)=",t(n),"graphs with Mob=2 and >= t-1 edges:",sorted(best[n],reverse=True))
print("Mob(K3)=",mob(T(3)))
random.seed(1); cnt=0; tested=0; types={}; mx={}
N=int(sys.argv[1])
def rnd():
    # random graphs biased towards the blocked structure: K4 abcd, v2, two neighbours
    n=random.randint(7,12); G=nx.gnp_random_graph(n,random.uniform(.2,.7)) if random.random()<.3 else nx.gnp_random_graph(n,random.uniform(.1,.9))
    G.add_edges_from(itertools.combinations(range(4),2))
    if random.random()<.8:
        for w in range(4):
            for x in list(G[w]):
                if x==6 : G.remove_edge(w,x)
        for u,s in ((4,(0,1)),(5,(0,3))):
            for w in range(4):
                if G.has_edge(u,w): G.remove_edge(u,w)
            for w in s: G.add_edge(u,w)
            G.add_edge(u,6)
        G.add_edge(4,5)
        for x in range(7,n):
            if random.random()<.6:
                for w in range(4):
                    if G.has_edge(x,w): G.remove_edge(x,w)
                for w in random.choice([(1,2,3),(1,2,3),(0,1,3),(0,1,2),(0,2,3),(0,1),(2,3)]): G.add_edge(x,w)
    return G
for _ in range(N):
    G=rnd()
    if not nx.is_connected(G): continue
    tested+=1; n=len(G); d=dist(G); allbad=True
    for W in itertools.combinations(range(n),4):
        if any(not G.has_edge(x,y) for x,y in itertools.combinations(W,2)): continue
        c,_s=reach(G,d,frozenset(W[:3]))
        if len(c)==n: allbad=False; continue
        cnt+=1
        assert any(all(d[u][w]>=2 for w in W) for u in range(n))
        big=[x for x in range(n) if x not in W and sum(G.has_edge(x,w) for w in W)>=3]
        assert any(all(not G.has_edge(x,a) for x in big) for a in W),(G.edges,W)
        types[len(big)]=types.get(len(big),0)+1
    if allbad:
        e=G.number_of_edges(); assert e<t(n); mx[n]=max(mx.get(n,-99),e-t(n))
print("random graphs",tested,"blocked K4s",cnt,"number of vertices with 3 neighbours:",sorted(types.items()),"max e-t(n,3) when all K4 are blocked",sorted(mx.items()))
