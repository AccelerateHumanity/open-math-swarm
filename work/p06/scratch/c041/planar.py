# anneal: planar graphs on small n with many induced C7 versus h_3(n)
import networkx as nx, random, math, time
def cnt(adj,n,L):
    # induced cycles of length L, start = min vertex
    t=0
    def ext(path,forb):
        nonlocal t
        u=path[-1]
        for w in range(path[0]+1,n):
            if not adj[u]>>w&1 or forb>>w&1: continue
            if len(path)==L-1:
                if adj[w]>>path[0]&1 and bin(adj[w]&mask(path)).count('1')==2 and w>path[1]: t+=1
            elif bin(adj[w]&mask(path)).count('1')==1: ext(path+[w],forb|1<<w)
    def mask(p):
        m=0
        for x in p:m|=1<<x
        return m
    for s in range(n):
        for a in range(s+1,n):
            if adj[s]>>a&1: ext([s,a],1<<s|1<<a)
    return t
def h(n,k):
    q=n-k-1; return math.prod((q+i)//k for i in range(k))
random.seed(3)
for n in range(8,15):
    best=0; T=time.time()
    while time.time()-T<14:
        G=nx.empty_graph(n); c=0; adj=[0]*n
        for e in random.sample([(i,j) for i in range(n) for j in range(i)],n*(n-1)//2):
            G.add_edge(*e)
            if G.number_of_edges()>n+4 or not nx.check_planarity(G)[0]: G.remove_edge(*e)
        for i in range(n): adj[i]=sum(1<<j for j in G[i])
        c=cnt(adj,n,7)
        for it in range(700):
            H=G.copy()
            for _ in range(random.choice((1,1,2,2,3))):
                a,b=random.sample(range(n),2)
                if H.has_edge(a,b): H.remove_edge(a,b)
                else: H.add_edge(a,b)
            if not nx.check_planarity(H)[0]: continue
            ad=[sum(1<<j for j in H[i]) for i in range(n)]; d=cnt(ad,n,7)
            if d>=c or random.random()<math.exp((d-c)/(0.15*(c+3)*(1-it/700)+1e-3)): G,c=H,d
            if c>best: best=c;bg=list(G.edges())
    print(n,'found',best,'h3',h(n,3),bg if best>h(n,3) else '',flush=True)
