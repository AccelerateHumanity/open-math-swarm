"""Continuum model for the Eulerian average-eccentricity conjectures (2611.12951, Conj 4.1 / 5.1).
Two-way 'path' pieces cost b vertices per layer, one-way 'cycle' pieces cost a per layer
(general case a=(d+2)/3,b=(d+1)/3 ; bipartite a=(d+1)/2,b=d/2).
Random cacti (trees of cycles and paths); ratio = avec*a/n must stay <=1+O(1/size) if the conjecture holds."""
import random, numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import shortest_path
def build(rng, pieces, maxlen):
    n=1; E=[]; w={0:0}; W=[0.0]
    for _ in range(pieces):
        r=rng.randrange(n); L=rng.randint(1,maxlen); new=list(range(n,n+L)); n+=L
        if rng.random()<.5:
            c=[r]+new
            for i in range(len(c)): E.append((c[i],c[(i+1)%len(c)]))
            W+= ['a']*L
        else:
            c=[r]+new
            for i in range(L): E+= [(c[i],c[i+1]),(c[i+1],c[i])]
            W+= ['b']*L
    return n,E,W
rng=random.Random(1)
res={}
pars=[('gen',d,(d+2)/3,(d+1)/3) for d in (2,3,4,8)]+[('bip',d,(d+1)/2,d/2) for d in (3,4,5,9)]
for t in range(2500):
    n,E,W=build(rng,rng.randint(1,6),rng.choice([5,30,80]))
    if n<60: continue
    M=csr_matrix((np.ones(len(E)),tuple(zip(*E))),shape=(n,n)); D=shortest_path(M,unweighted=True)
    ecc=D.max(1)
    for name,d,a,b in pars:
        w=np.array([0]+[a if x=='a' else b for x in W[1:]]); N=w.sum()
        ex=(w@ecc)/N-N/a   # additive excess
        k=(name,d)
        if ex>res.get(k,(-1e9,))[0]: res[k]=(ex,n,W.count('a'),W.count('b'))
for k,v in res.items(): print(k,v)
