import sys; sys.argv=['x','0','0']
exec(open('/home/user/open-math-swarm/work/p06/scratch/c032/cay.py').read().split('maxS=int')[0])
import networkx as nx, itertools
from networkx.algorithms.isomorphism import DiGraphMatcher
G=groups['Dic3']; idx={g:i for i,g in enumerate(G)}
def mul(g,h): return tuple(g[h[i]] for i in range(len(g)))
S=[G[1],G[5],G[9]]
order=lambda g: next(k for k in range(1,30) if closure([g])[0] is not None and len(closure([g]))==k)
print("orders",[len(closure([s])) for s in S],"gen size",len(closure(S)))
D=nx.DiGraph(); D.add_nodes_from(range(12))
for g in G:
    for x in S: D.add_edge(idx[g],idx[mul(g,x)])
def N2(D,v,rev=False):
    nb=set(D.predecessors(v)) if rev else set(D.successors(v))
    s=set()
    for u in nb: s|=set(D.predecessors(u)) if rev else set(D.successors(u))
    return len(s-nb-{v})
print([ (D.out_degree(v),N2(D,v),D.in_degree(v),N2(D,v,True)) for v in D])
print("digons",any(D.has_edge(b,a) for a,b in D.edges()))
def powcyc(n,k):
    E=nx.DiGraph(); E.add_nodes_from(range(n))
    for i in range(n):
        for t in range(1,k+1): E.add_edge(i,(i+t)%n)
    return E
C4E3=nx.DiGraph(); C4E3.add_nodes_from(range(12))
for a in range(4):
    for x in range(3):
        for y in range(3): C4E3.add_edge(3*a+x,3*((a+1)%4)+y)
print("iso C12^3",DiGraphMatcher(D,powcyc(12,3)).is_isomorphic(),"iso C4[E3]",DiGraphMatcher(D,C4E3).is_isomorphic())
print(sorted(D.edges()))
print("strongly conn", nx.is_strongly_connected(D))
