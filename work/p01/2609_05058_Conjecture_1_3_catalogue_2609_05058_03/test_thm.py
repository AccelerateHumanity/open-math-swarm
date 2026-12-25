# Sanity test of Theorem A's conclusion on random graphs where Cond holds (incl. non-regular F).
import random, networkx as nx
from cond import cond, r0
from rigcheck import sharp
random.seed(1); tested=0
for trial in range(60):
    n=random.randint(8,40); D=random.randint(1,4)
    if random.random()<0.5 and (n*D)%2==0:
        F=nx.random_regular_graph(D,n,seed=random.randrange(10**6))
    else:
        F=nx.gnm_random_graph(n,random.randint(1,n*D//2),seed=random.randrange(10**6))
        while max(dict(F.degree()).values())>D:
            u=max(F.degree(),key=lambda x:x[1])[0]; F.remove_edge(*list(F.edges(u))[0])
    E=F.number_of_edges(); Dm=max(dict(F.degree()).values()); r=r0(E)
    if E==0 or not cond(r,Dm,E,n): continue
    ok,d=sharp(F); tested+=1
    assert ok,(n,Dm,E)
print("tested",tested,"all Maxwell-sharp")
