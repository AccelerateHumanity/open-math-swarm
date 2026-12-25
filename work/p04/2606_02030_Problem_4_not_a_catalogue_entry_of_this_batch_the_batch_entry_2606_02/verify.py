"""Runs the construction of the proof on random graphs and checks the result.
I maximal independent; G-I split so main pieces have degree <= d-1; proper d-edge-colouring
(found by SAT, exists by Vizing); edges to I coloured with the missing colours."""
import random, networkx as nx
from pysat.solvers import Cadical153
def proper(H,d):
    E=list(H.edges()); s=Cadical153(); x=lambda i,c:i*d+c+1
    ix={}
    for i,(a,b) in enumerate(E):
        ix[a,b]=ix[b,a]=i; s.add_clause([x(i,c) for c in range(d)])
    for v in H:
        N=[ix[v,w] for w in H[v]]
        for i in range(len(N)):
            for j in range(i):
                for c in range(d): s.add_clause([-x(N[i],c),-x(N[j],c)])
    assert s.solve(); m=set(l for l in s.get_model() if l>0)
    return {(a,b):next(c for c in range(d) if x(i,c) in m) for (a,b),i in ix.items()}
def run(G):
    d=min(dict(G.degree()).values())
    if d<2: return
    I=set()
    for v in random.sample(list(G),len(G)):
        if not I & set(G[v]): I.add(v)
    S={v:set([w for w in G[v] if w not in I][:d-1]) for v in G if v not in I}
    pt=lambda v,w:(v,None) if w in S[v] else (v,w)
    H=nx.Graph(); 
    R=[(v,w) for v,w in G.edges() if v not in I and w not in I]
    for v,w in R: H.add_edge(pt(v,w),pt(w,v))
    assert H.number_of_edges()==len(R) and all(k<=d-1 for _,k in H.degree())
    c=proper(H,d); col={}
    for v,w in R: col[v,w]=col[w,v]=c[pt(v,w),pt(w,v)]
    for v in S:
        J=[w for w in G[v] if w in I]
        M=[k for k in range(d) if k not in {col[v,w] for w in G[v] if w not in I}]
        assert J and len(M)<=len(J)
        for i,w in enumerate(J): col[v,w]=col[w,v]=M[i] if i<len(M) else 0
    see={v:{col[v,w] for w in G[v]} for v in G}
    assert all(len(see[u]|see[v])==d for u,v in G.edges())
random.seed(1); n=0
for n0 in range(3,17): run(nx.complete_graph(n0)); n+=1
for _ in range(3000):
    k=random.randint(4,22); run(nx.gnp_random_graph(k,random.uniform(.3,.95),seed=random.randrange(10**9))); n+=1
    dd=random.randint(2,min(8,k-1)); 
    if k*dd%2==0: run(nx.random_regular_graph(dd,k,seed=random.randrange(10**9))); n+=1
print("all checks passed on",n,"graphs")
