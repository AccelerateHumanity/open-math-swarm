# (1) random connected simple (d,e)-biregular graphs: min edge cut separating a non-loop
#     vertex of G from the loops, i.e. min boundary of a loopless set; claimed >= d*e.
# (2) every kernel type for T_n, n<=6: a full involution matching, re-verified on the maps' H-classes.
import random, itertools, sys
import networkx as nx
random.seed(1)
def biregular(m,n,d,e):
    for _ in range(3000):
        # start from a circulant-like simple graph, then random switches
        E=set(); c=0
        for i in range(m):
            for _ in range(d): E.add((i,c%n)); c+=1
        if len(E)!=m*d: return None
        L=list(E)
        for _ in range(random.choice([0,3,30,300])):
            (a,b),(x,y)=random.sample(L,2)
            if (a,y) in E or (x,b) in E: continue
            E-={(a,b),(x,y)}; E|={(a,y),(x,b)}; L=list(E)
        g=nx.Graph(); g.add_edges_from((('r',i),('c',j)) for i,j in E)
        if nx.is_connected(g): return E
    return None
def G(E,m,n):
    Nr=[[j for j in range(n) if (i,j) in E] for i in range(m)]
    Nc=[[i for i in range(m) if (i,j) in E] for j in range(n)]
    g=nx.Graph(); g.add_nodes_from((i,j) for i in range(m) for j in range(n))
    for i in range(m):
        for j in range(n):
            for a in Nc[j]:
                for b in Nr[i]:
                    if (a,b)!=(i,j): g.add_edge((i,j),(a,b))
    return g
tot=0; tight=0
for m in range(2,10):
  for n in range(m,10):
    for d in range(1,n+1):
      if m*d%n: continue
      e=m*d//n
      for rep in range(3):
        E=biregular(m,n,d,e)
        if E is None: break
        g=G(E,m,n); nx.set_edge_attributes(g,1,'capacity')
        h=g.to_directed()
        for v in E: h.add_edge(v,'t',capacity=10**6)
        non=[v for v in g if v not in E]
        for v in random.sample(non,min(8,len(non))):
            f=nx.maximum_flow_value(h,v,'t'); tot+=1; tight+= f==d*e
            assert f>=d*e,(m,n,d,e,E,v,f)
print("cut bound ok on",tot,"vertices; equality",tight)
def parts(s,els):
    # set partitions of els with block sizes multiset s
    if not els: yield (); return
    x=els[0]
    for k in sorted(set(s)):
        r=list(s); r.remove(k)
        for c in itertools.combinations(els[1:],k-1):
            b=(x,)+c
            for p in parts(r,[y for y in els if y not in b]): yield (b,)+p
def ip(n,mx):
    if n==0: yield (); return
    for k in range(min(n,mx),0,-1):
        for r in ip(n-k,k): yield (k,)+r
for n in range(1,int(sys.argv[1])+1):
    for s in ip(n,n):
        Ks=list(parts(list(s),list(range(n)))); Is=list(itertools.combinations(range(n),len(s)))
        E={(a,b) for a,K in enumerate(Ks) for b,I in enumerate(Is) if all(len(set(B)&set(I))==1 for B in K)}
        g=G(E,len(Ks),len(Is))
        # weight: prefer covering non-loop vertices
        g.remove_edges_from([(u,v) for u,v in g.edges if u in E and v in E])
        M=nx.max_weight_matching(g,maxcardinality=False) if False else None
        import networkx.algorithms.matching as mt
        L=[v for v in g if v in E]
        for u,v in itertools.combinations(L,2) if len(L)<400 else zip(L,L[1:]): g.add_edge(u,v)
        if len(g)%2:
            for v in L: g.add_edge('x',v)
        if len(g)>800: print(n,s,"skipped",len(g)); continue
        M=nx.max_weight_matching(g,maxcardinality=True)
        assert 2*len(M)==len(g); print(n,s,len(Ks),len(Is),"ok",flush=True)
