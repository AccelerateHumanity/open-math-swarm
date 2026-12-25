# Counterexample family to Conjecture 2 of 2607.09624: balanced blow-up of C_{2k+1} plus one vertex w (or two, w and w')
# joined to the adjacent unblown hubs u,v and to one outer vertex of each neighbouring blown-up class.
import networkx as nx, math, sys
def G_(sizes,extra):
    k=len(sizes); G=nx.Graph()
    # hubs H0..Hk, class i between H_{i} and H_{i+1}, edge Hk-H0
    for i,a in enumerate(sizes):
        for j in range(a): G.add_edge(('h',i),(i,j)); G.add_edge(('h',i+1),(i,j))
    G.add_edge(('h',k),('h',0))
    for e in range(extra):
        w=('w',e)
        for x in (('h',0),('h',k),(0,0 if e==0 else sizes[0]-1),(k-1,0 if e==0 else sizes[-1]-1)): G.add_edge(w,x)
    return nx.convert_node_labels_to_integers(G)
def induced(G,L):
    t=0
    def ext(p,forb):
        nonlocal t
        for w in G[p[-1]]:
            if w<=p[0] or w in forb: continue
            if len(p)==L-1:
                t+= w>p[1] and p[0] in G[w]
            elif p[0] not in G[w]: ext(p+[w],forb|set(G[p[-1]])|{w})
    for s in G:
        for a in G[s]:
            if a>s: ext([s,a],{s,a})
    return t
def h(n,k): return math.prod((n-k-1+i)//k for i in range(k))
for k,m in ((3,2),(3,3),(3,4),(3,5),(3,6),(3,8),(4,3),(4,4),(5,3)):
    for ex in (0,1,2):
        G=G_([m]*k,ex); n=len(G); c=induced(G,2*k+1)
        f=m**k+ex*2*(m-1)*m**(k-2)*(1 if True else 0)
        print('k',k,'m',m,'extra',ex,'n',n,'planar',nx.check_planarity(G)[0],'count',c,'formula',f,'h',h(n,k),'BEATS' if c>h(n,k) else '')
