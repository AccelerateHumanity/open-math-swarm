import sys,subprocess,networkx as nx
D=sys.argv[1]
from collections import Counter
def run(gs,mode=[]):
    r=subprocess.run([D+'/zomb']+mode,input='\n'.join(gs)+'\n',capture_output=True,text=True).stdout.split('\n')
    return [l.split(' ',2) for l in r if l]
import shutil
geng=shutil.which('geng') or shutil.which('nauty-geng')
for n in (5,6,7): 
    print('C',n,run([nx.to_graph6_bytes(nx.cycle_graph(n),header=False).decode().strip()]))
print('K34',run([nx.to_graph6_bytes(nx.complete_bipartite_graph(3,4),header=False).decode().strip()]))
for n in ():
    g=subprocess.run([geng,'-q','-c','-d3','-D3',str(n)],capture_output=True,text=True).stdout.split()
    g=[x for x in g if not nx.has_bridges(nx.from_graph6_bytes(x.encode()))]
    r=run(g); print('cubic',n,len(g),Counter(x[1] for x in r),[x for x in r if int(x[1])<n][:8],flush=True)
# connected cographs without universal vertex
from functools import lru_cache
import itertools
def parts(n,m):
    if n==0: yield []; return
    for i in range(min(n,m),0,-1):
        for p in parts(n-i,i): yield [i]+p
@lru_cache(None)
def conn(n): # connected cographs = complements of disconnected
    return [nx.complement(G) for G in disc(n)] if n>1 else [nx.empty_graph(1)]
@lru_cache(None)
def disc(n):
    out=[]
    for p in parts(n,n):
        if len(p)<2: continue
        c=Counter(p); ch=[list(itertools.combinations_with_replacement(range(len(conn(k))),m)) for k,m in c.items()]
        ks=list(c)
        for sel in itertools.product(*ch):
            G=nx.empty_graph(0)
            for k,s in zip(ks,sel):
                for i in s: G=nx.disjoint_union(G,conn(k)[i])
            out.append(G)
    return out
def f(G):
    C=nx.complement(G); q=sorted(len(c)-1-max(G.subgraph(c).degree(v) for v in c) for c in map(list,nx.connected_components(C)))
    return q[0]+q[1]
for n in map(int,sys.argv[2].split(",")):
    L=[G for G in conn(n) if max(dict(G.degree).values())<n-1]
    r=run([nx.to_graph6_bytes(G,header=False).decode().strip() for G in L])
    bad=[(x[1],f(G),x[2]) for x,G in zip(r,L) if int(x[1])!=f(G)]
    print('cograph',n,len(L),'bad',len(bad),bad[:4],flush=True)
