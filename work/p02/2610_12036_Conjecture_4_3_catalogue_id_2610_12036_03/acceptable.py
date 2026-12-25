# enumerate R_{2,n}-acceptable graphs (Lemma 3.3 of the paper): Laman, no proper tight subgraph on >=4 vertices, G-e+f never isomorphic to G
import sys, subprocess, itertools
import networkx as nx
from itertools import combinations
n=int(sys.argv[1])
def canon(gs):
    p=subprocess.run(['nauty-labelg','-q','-g'],input='\n'.join(gs)+'\n',capture_output=True,text=True)
    return p.stdout.split()
out=subprocess.run(['nauty-geng','-q','-c','-d3',str(n),f'{2*n-3}:{2*n-3}'],capture_output=True,text=True).stdout.split()
masks=[(m,[i for i in range(n) if m>>i&1]) for m in range(1,1<<n)]
masks=[(m,len(v)) for m,v in masks if 3<len(v)<n]
lam=0;mig=[]
for s in out:
    G=nx.from_graph6_bytes(s.encode())
    em=[(1<<a)|(1<<b) for a,b in G.edges()]
    ok=True;tight=False
    for m,k in masks:
        c=0
        for e in em:
            if e&m==e:c+=1
        if c>2*k-3: ok=False;break
        if c==2*k-3: tight=True
    if ok:
        lam+=1
        if not tight:mig.append(s)
print(n,'min-degree-3 connected',len(out),'Laman',lam,'MIG',len(mig),flush=True)
acc=[]
for s in mig:
    G=nx.from_graph6_bytes(s.encode())
    c0=canon([s])[0]; L=[]
    d0=sorted(d for _,d in G.degree())
    for f in nx.non_edges(G):
        for e in G.edges():
            H=G.copy();H.remove_edge(*e);H.add_edge(*f)
            if sorted(d for _,d in H.degree())==d0:
                L.append(nx.to_graph6_bytes(H,header=False).decode().strip())
    if not L or c0 not in canon(L): acc.append(s); print(s,sorted(G.degree(),key=lambda t:-t[1])[:3],'bip' if nx.is_bipartite(G) else '',list(G.edges()) if n<=9 else '',flush=True)
print('acceptable',len(acc))
