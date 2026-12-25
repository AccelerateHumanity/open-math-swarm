"""Referee check, independent of the author's code.
Every 2-level polytope is affinely a 0/1 polytope. Enumerate ALL full-dimensional 0/1 polytopes in
dimension d<=4 up to cube symmetry, compute vol(P)vol((P-P)^o)(d!)^2/F(P), and compare the types with
ratio 1 with the list of faces of Hanner polytopes built recursively from vertex coordinates."""
import itertools, math, sys
import numpy as np
from scipy.spatial import ConvexHull
def facets(V):
    H=ConvexHull(V); E={tuple(np.round(e,7)+0.0) for e in H.equations}
    return H.volume,np.array(sorted(E))
def data(V):
    V=np.array(V,float); d=V.shape[1]
    if d==1: V=np.array([[V.min()],[V.max()]]); return 1.0,2,None
    vol,E=facets(V)
    inc=[frozenset(np.where(abs(V@e[:-1]+e[-1])<1e-6)[0]) for e in E]
    from functools import lru_cache
    @lru_cache(None)
    def fl(F):
        if len(F)==1: return 1
        c={F&G for G in inc if not F<=G}-{frozenset()}
        return sum(fl(c1) for c1 in c if not any(c1<c2 for c2 in c))
    n=fl(frozenset(range(len(V))))
    diff=np.unique(np.round((V[:,None]-V[None]).reshape(-1,d),9),axis=0)
    _,ED=facets(diff); polar=ED[:,:-1]/(-ED[:,-1:])
    ratio=vol*ConvexHull(polar).volume*math.factorial(d)**2/n
    M=np.array([[int(i in G) for i in range(len(V))] for G in inc])
    return ratio,n,M
def key(M):
    import networkx as nx
    f,v=M.shape; g=nx.Graph()
    for i in range(f): g.add_node(('f',i),c='f')
    for j in range(v): g.add_node(('v',j),c='v')
    g.add_edges_from((('f',i),('v',j)) for i in range(f) for j in range(v) if M[i,j])
    return g
def dedupe(items):
    import networkx as nx
    out=[]
    for M in items:
        g=key(M)
        if not any(h.number_of_edges()==g.number_of_edges() and len(h)==len(g) and
          nx.is_isomorphic(g,h,node_match=lambda a,b:a['c']==b['c']) for h in out): out.append(g)
    return out
# faces of Hanner polytopes from coordinates
def prod(A,B): return [a+b for a in A for b in B]
def fsum(A,B):
    za=(0,)*len(A[0]); zb=(0,)*len(B[0]); return [a+zb for a in A]+[za+b for b in B]
def join(A,B):
    la=len(A[0]) if A[0] else 0; lb=len(B[0]) if B[0] else 0
    return [a+(0,)*lb+(0,) for a in A]+[(0,)*la+b+(1,) for b in B]
def build(D):
    han={1:[[(-1,),(1,)]]}; allp={0:[[()]],1:[[(-1,),(1,)]]}
    for d in range(2,D+1):
        han[d]=[f(A,B) for a in range(1,d//2+1) for A in han[a] for B in han[d-a] for f in (prod,fsum)]
        allp[d]=han[d]+[prod(A,B) for a in range(1,d//2+1) for A in allp[a] for B in allp[d-a]]+\
          [join(A,B) for a in range(0,(d-1)//2+1) for A in allp[a] for B in allp[d-1-a]]
    return allp
HH=build(4)
for d in (2,3,4):
    cube=list(itertools.product((0,1),repeat=d)); idx={c:i for i,c in enumerate(cube)}
    sym=[[idx[tuple(c[p[i]]^s[i] for i in range(d))] for c in cube] for p in itertools.permutations(range(d)) for s in cube]
    seen=bytearray(1<<(1<<d)); eq=[]; tot=0; best=0; mx=0
    for m in range(1,1<<(1<<d)):
        if seen[m]: continue
        S=[i for i in range(1<<d) if m>>i&1]
        for g in sym: seen[sum(1<<g[i] for i in S)]=1
        V=np.array([cube[i] for i in S])
        if len(S)<=d or np.linalg.matrix_rank(V[1:]-V[0])<d: continue
        r,n,M=data(V); tot+=1; mx=max(mx,r)
        if r>1-1e-6: eq.append(M)
        else: best=max(best,r)
    hh=[]; bad=0
    for V in HH[d]:
        r,n,M=data(V); hh.append(M); bad+=abs(r-1)>1e-6
    E=dedupe(eq); H=dedupe(hh)
    import networkx as nx
    nm=lambda a,b:a['c']==b['c']
    same=len(E)==len(H) and all(any(nx.is_isomorphic(a,b,node_match=nm) for b in H) for a in E)
    print('d',d,'0/1 classes',tot,'max ratio',round(mx,7),'equality types',len(E),'HH types',len(H),'HH with ratio!=1:',bad,'lists agree',same,'largest ratio <1:',round(best,5),flush=True)
