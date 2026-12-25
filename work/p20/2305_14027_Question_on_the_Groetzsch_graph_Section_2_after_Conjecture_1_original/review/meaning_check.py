"""Meaning check: the Lean arcs give the Groetzsch graph of Figure 3a, and a perturbed
position p has an equivalent, non-congruent q (rebuilt from the edge equations, high precision)."""
import networkx as nx, random
from itertools import product, combinations
from mpmath import mp, mpf, matrix, cholesky, sqrt
mp.dps=60
A=set()
for i in range(5):
    A|={frozenset(e) for e in [(f'v{i}',f'v{(i+1)%5}'),(f'u{i}',f'v{(i-1)%5}'),(f'u{i}',f'v{(i+1)%5}'),(f'u{i}','w')]}
G=nx.Graph([tuple(e) for e in A])
fig={'v0':'v1 v4 u1 u4','v1':'v0 v2 u0 u2','v2':'v1 v3 u1 u3','v3':'v2 v4 u2 u4','v4':'v3 v0 u0 u3',
     'u0':'v1 v4 w','u1':'v0 v2 w','u2':'v1 v3 w','u3':'v2 v4 w','u4':'v0 v3 w','w':'u0 u1 u2 u3 u4'}
assert all(set(G[x])==set(s.split()) for x,s in fig.items())  # adjacency read off Figure 3a
def col(k):
    V=list(G)
    def rec(i,c): return i==len(V) or any(all(c.get(y)!=a for y in G[V[i]]) and rec(i+1,{**c,V[i]:a}) for a in range(k))
    return rec(0,{})
print(len(G),G.number_of_edges(),'triangles',sum(nx.triangles(G).values()),'3-col',col(3),'4-col',col(4),
      'Mycielski(C5)',nx.is_isomorphic(G,nx.mycielski_graph(4)))
p0=dict(w=-1,u0=-3,u1=1,u2=-3,u3=5,u4=0,v0=-5,v1=3,v2=-5,v3=3,v4=0)
a=dict(u0=0,u1=-1,u3=4,v0=3,v1=-1,v2=-3,v4=1); M=list(a); F=[x for x in p0 if x not in a]
random.seed(1)
for eps in [mpf(0),mpf('1e-4'),mpf('1e-3')]:
    p={x:mpf(t)+eps*(mpf(random.random())*2-1) for x,t in p0.items()}
    c={x:[y for y in G[x] if y in F] for x in M}; assert all(len(t)==1 for t in c.values())
    h={x:(p[x]-p[c[x][0]])**2-(a[x]-p[c[x][0]])**2 for x in M}
    Gr=matrix(7,7)
    for i,j in product(range(7),repeat=2):
        x,y=M[i],M[j]
        Gr[i,j]=h[x] if i==j else (h[x]+h[y]-(p[x]-p[y])**2+(a[x]-a[y])**2)/2 if G.has_edge(x,y) else mpf(0)
    L=cholesky(Gr)   # raises if not positive definite
    q={y:[p[y]]+[mpf(0)]*7 for y in F}|{M[i]:[mpf(a[M[i]])]+[L[i,k] for k in range(7)] for i in range(7)}
    d=lambda x,y: sqrt(sum((s-t)**2 for s,t in zip(q[x],q[y])))
    err=max(abs(d(x,y)-abs(p[x]-p[y])) for x,y in G.edges)
    print('eps',eps,'distinct coords',len(set(p.values())),'max edge error',mp.nstr(err,3),
          'u0v3: q',mp.nstr(d('u0','v3'),8),'p',mp.nstr(abs(p['u0']-p['v3']),8))
