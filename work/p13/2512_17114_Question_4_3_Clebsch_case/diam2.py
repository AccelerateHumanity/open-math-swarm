from star import *
import networkx as nx
N=[sum(1<<y for y in V if adj(x,y)) for x in V]
res=[]
for W in range(1,1<<16):
    ok=True; b=[x for x in V if W>>x&1]
    for i,x in enumerate(b):
        for y in b[:i]:
            if not adj(x,y) and not (N[x]&N[y]&W): ok=False;break
        if not ok:break
    if ok: res.append(W)
seen=set();orb=[]
for W in res:
    if W in seen: continue
    im={sum(1<<g[x] for x in V if W>>x&1) for g in auts}; seen|=im
    b=[x for x in V if W>>x&1]; G=nx.Graph(); G.add_nodes_from(b); G.add_edges_from((x,y) for x in b for y in b if x<y and adj(x,y))
    bad=sum(1 for i,x in enumerate(b) for y in b[:i] if not adj(x,y) and bin(N[x]&N[y]&W).count('1')==1)
    orb.append((len(b),b,sorted(d for _,d in G.degree()),'nonadj pairs with 1 common nbr:',bad,'orbit',len(im)))
for o in sorted(orb): print(o)
