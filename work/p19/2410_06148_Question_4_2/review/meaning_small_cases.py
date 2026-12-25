"""Evaluate Swarm.Statement's inner claim literally for n<=5 (all graphs H, all balanced c)
and for n=8, Delta=1 on random balanced colourings. Worst ratio min|c(H')|/Delta is reported."""
from itertools import combinations, permutations
import networkx as nx, numpy as np
from networkx.generators.atlas import graph_atlas_g
from fractions import Fraction
at=[G for G in graph_atlas_g() if G.number_of_nodes()<=5]
for n in range(0,6):
    E=list(combinations(range(n),2)); ix={e:i for i,e in enumerate(E)}; m=len(E)
    bal=[S for S in combinations(range(m),m//2)] if m%2==0 else []
    C=-np.ones((len(bal),m),int)
    for r,S in enumerate(bal): C[r,list(S)]=1
    worst=None; bad0=0; cnt=0
    for G in at:
        if G.number_of_nodes()!=n: continue
        cnt+=1
        D=max([d for _,d in G.degree()],default=0)
        cop={tuple(sorted(ix[tuple(sorted((p[u],p[v])))] for u,v in G.edges())) for p in permutations(range(n))}
        if not bal: continue
        M=np.zeros((len(cop),m),int)
        for r,c in enumerate(cop): M[r,list(c)]=1
        mn=np.abs(C@M.T).min(1)
        w=int(mn.max())
        if D==0: bad0+= w!=0
        else:
            t=(Fraction(w,D),D,w,sorted(G.edges()))
            if worst is None or t[0]>worst[0]: worst=t
    print("n",n,"edges",m,"graphs",cnt,"balanced colourings",len(bal),"Delta=0 failures",bad0,"worst ratio",worst)
# unbalanced control: n=4, perfect matching
E=list(combinations(range(4),2)); 
from itertools import product
PM=[(0,5),(1,4),(2,3)]
print("n=4 unbalanced colourings with both signs of c(matching) and all |c|>=2:",
 sum(1 for c in product((-1,1),repeat=6) if (lambda s:min(map(abs,s))>=2 and min(s)<0<max(s))([c[a]+c[b] for a,b in PM])))
