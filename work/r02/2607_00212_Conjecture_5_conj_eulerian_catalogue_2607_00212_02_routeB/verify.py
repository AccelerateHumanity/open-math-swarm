"""Independent verification of cert.txt (written separately from the generator tree2.cpp).
1. Re-enumerates all children of every node and checks every leaf.
2. End to end: for real Eulerian graphs, takes an Euler tour, walks down the tree to a leaf,
   builds the 3-colouring and checks it directly against the definition."""
import random, itertools, sys
import networkx as nx
# types: 0 = exactly one edge, 1,2 = residue mod 3 (length>=2), 3 = residue 0
def ty(L): return 0 if L==1 else (L%3 or 3)
def res(t): return 1 if t==0 else t%3
def parse(s):
    pos=0
    def node():
        nonlocal pos
        if s[pos]=='b': pos+=1; return ('b',)
        if s[pos]=='c':
            j=s.index(']',pos); r=[int(z) for z in s[pos+2:j].split(',')]; pos=j+1; return ('c',r)
        assert s[pos]=='e'; j=s.index('(',pos); k=int(s[pos+1:j]); pos=j+1; ch=[node()]
        while s[pos]==' ': pos+=1; ch.append(node())
        assert s[pos]==')'; pos+=1; return ('e',k,ch)
    t=node(); assert pos==len(s); return t
def splits(t): return [(p,q) for p in range(4) for q in range(4) if (res(p)+res(q))%3==res(t)]
def children(d2,cfg,k):
    l,t=cfg[k]; assert t!=0; n=len(d2); out=[]
    for rt in [r for r in (0,1,2,3) if (1+res(r))%3==res(t)]:
        ins=lambda y: cfg[:k]+[(l,0),(y,rt)]+cfg[k+1:]
        out.append((d2+[1],ins(n)))
        out+=[(d2,ins(u)) for u in range(n)]
        c=ins(n)
        for j,(a,s) in enumerate(c):
            if s:
                out+=[(d2+[0],c[:j]+[(a,p),(n,q)]+c[j+1:]) for p,q in splits(s)]
    return out
def bad(d2,cfg):
    if any(d2[v] and [a for a,_ in cfg].count(v)>1 for v in range(len(d2))): return True
    E=[tuple(sorted((cfg[i][0],cfg[(i+1)%len(cfg)][0]))) for i in range(len(cfg)) if cfg[i][1]==0]
    return any(a==b for a,b in E) or len(set(E))<len(E)
def dec(t,o):   # start colour, direction, last colour
    if t==0: return o,1,o
    a=o//2; d=2 if o%2 else 1
    return a,d,(a+d*(res(t)-1))%3
def leaf_ok(d2,cfg,col):
    k=len(cfg); assert len(col)==k
    S=[dec(cfg[i][1],col[i]) for i in range(k)]
    X=[[0]*3 for _ in d2]
    for i in range(k):
        for z in range(3): X[cfg[i][0]][z]+=(S[i-1][2]==z)+(S[i][0]==z)-1
    for v in range(len(d2)):
        if not d2[v] and max(X[v])>0: return False
    for i in range(k):
        u,v=cfg[i][0],cfg[(i+1)%k][0]; a,d,b=S[i]
        for z in range(3):
            if cfg[i][1]==0:
                if X[u][z]+X[v][z]>(1 if z==a else -1): return False
            else:
                if X[u][z]+(0 if z in(a,(a+d)%3) else -1)>(1 if z==a else -1): return False
                if X[v][z]+(0 if z in(b,(b-d)%3) else -1)>(1 if z==b else -1): return False
    return True
stat={'b':0,'c':0,'e':0}
def check(d2,cfg,t):
    stat[t[0]]+=1
    if t[0]=='b': assert bad(d2,cfg); return
    if t[0]=='c': assert leaf_ok(d2,cfg,t[1]),(d2,cfg,t); return
    ch=children(d2,cfg,t[1]); assert len(ch)==len(t[2]); 
    for (a,b),s in zip(ch,t[2]): check(a,b,s)
CERT={}
for line in open(sys.path[0]+'/cert.txt'):
    h,s=line.rstrip('\n').split(' | '); w=h.split(); d2=[int(w[1][3:])]
    cfg=[(0,{'E':0,'1':1,'2':2,'0':3}[z.split(':')[1]]) for z in w[2:]]
    CERT[(tuple(d2),tuple(cfg))]=parse(s); check(d2,cfg,CERT[(tuple(d2),tuple(cfg))])
assert all(((0,),((0,p),(0,q))) in CERT for p in range(4) for q in range(4)) and all(((1,),((0,t),)) in CERT for t in range(4))
print('certificate verified:',stat)
def colour(G,start):
    tour=[u for u,_ in nx.eulerian_circuit(G,start)]; m=len(tour)
    occ={}
    for i,v in enumerate(tour): occ.setdefault(v,[]).append(i)
    name=[tour[0]]; d2=[1 if len(occ[tour[0]])==1 else 0]
    cuts=[0] if d2[0] else [0,occ[tour[0]][1]]
    def cfg(): 
        c=sorted(cuts); return [(name.index(tour[c[i]]),ty((c+[m])[i+1]-c[i])) for i in range(len(c))]
    t=CERT[(tuple(d2),tuple(cfg()))]; depth=0
    while t[0]=='e':
        k=t[1]; c=sorted(cuts); C=cfg(); od=list(d2); q=c[k]+1; y=tour[q]
        ch=children(od,C,k); cuts.append(q)
        if y not in name:
            name.append(y); d2.append(1 if len(occ[y])==1 else 0)
            if not d2[-1]: cuts.append(random.choice([z for z in occ[y] if z!=q]))
        t=t[2][ch.index((d2,cfg()))]; depth+=1
    assert t[0]=='c'
    c=sorted(cuts)+[m]; C=cfg(); colr=[]
    for i in range(len(C)):
        a,d,b=dec(C[i][1],t[1][i]); colr+=[(a+d*r)%3 for r in range(c[i+1]-c[i])]; assert colr[-1]==b
    col={frozenset((tour[i],tour[(i+1)%m])):colr[i] for i in range(m)}; assert len(col)==G.number_of_edges()
    for u,v in G.edges():
        cnt=[0]*3
        for e in list(G.edges(u))+list(G.edges(v)):
            if frozenset(e)!=frozenset((u,v)): cnt[col[frozenset(e)]]+=1
        assert 2*max(cnt)<=G.degree(u)+G.degree(v)-2,(G.edges(),col)
    return depth
random.seed(1); cntg=0; dep={}
def test(G):
    global cntg
    for s in G.nodes(): d=colour(G,s); dep[d]=dep.get(d,0)+1
    cntg+=1
for G in nx.graph_atlas_g():
    if G.number_of_edges() and nx.is_connected(G) and all(d%2==0 for _,d in G.degree()): test(G)
print('atlas Eulerian graphs coloured:',cntg)
for it in range(4000):
    k=random.randint(3,14); G=nx.Graph(); G.add_nodes_from(range(k))
    for _ in range(random.randint(1,8)):        # symmetric difference of random cycles
        c=random.sample(range(k),random.randint(3,k))
        for i in range(len(c)):
            e=(c[i],c[i-1]); G.remove_edge(*e) if G.has_edge(*e) else G.add_edge(*e)
    H=[x for x in nx.connected_components(G) if len(x)>1]
    if H: test(G.subgraph(max(H,key=len)).copy())
for it in range(1500): 
    G=nx.random_regular_graph(4,random.randint(5,30),seed=it)
    if it%2:
        for e in random.sample(list(G.edges()),random.randint(0,G.number_of_edges())):
            G.remove_edge(*e); x=G.number_of_nodes(); G.add_edges_from([(e[0],x),(x,e[1])])
    if nx.is_connected(G): test(G)
print('graphs coloured and checked:',cntg,'leaf depths:',dep)
