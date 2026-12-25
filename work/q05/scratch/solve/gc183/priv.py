import networkx as nx, itertools,sys
def surv(l,p):
    g=nx.Graph(); 
    S={(7,4):[2,3],(9,3):None}
    N=[]
    for i in range(l):
        g.add_edge(('x',i),('x',(i+1)%l))
        for d in (0,1,p,p+1): g.add_edge(('u',i),('x',(i+d)%l))
    ds=[p, l-p] + ([p-1,l-p+1] if 2*p-1==l else []) + ([p+1,l-p-1] if 2*p+1==l else [])
    for i in range(l):
        for d in ds: g.add_edge(('u',i),('u',(i+d)%l))
    return g
l,p=int(sys.argv[1]),int(sys.argv[2])
g=surv(l,p); V=list(g)
seen=set(); bad={}
def fail(W):
    h=g.subgraph(W)
    if not nx.is_connected(h) or not nx.is_bipartite(h) or max(dict(h.degree()).values())>2: return 'notpath'
def rec(path):
    for y in V:
        if y in path: continue
        nb=[z for z in path if g.has_edge(y,z)]
        if nb==[path[-1]]: rec(path+[y])
        elif len(path)>=3 and set(nb)=={path[0],path[-1]} and len(nb)==2:
            if len(path)%2==1: check(path+[y],True)
    if len(path)>=3 and all(not((len(nb:=[z for z in path if g.has_edge(y,z)])==1 and nb[0] in(path[0],path[-1])) or (len(path)%2==1 and set(nb)=={path[0],path[-1]})) for y in V if y not in path):
        check(path,False)
def check(W,cyc):
    k=frozenset(W)
    if k in seen: return
    seen.add(k)
    es=[(W[i-1],W[i]) for i in range(len(W))] if cyc else [(W[0],W[-1])]
    for e in es:
        if not any(set(z for z in W if g.has_edge(y,z))==set(e) for y in V if y not in W):
            bad.setdefault((len(W),cyc),[]).append((W,e))
for v in V: rec([v])
print(l,p,len(seen),{k:len(v) for k,v in bad.items()})
for k,v in bad.items():
    for w in v[:3]: print(k,[a+str(b) for a,b in w[0]],w[1])
