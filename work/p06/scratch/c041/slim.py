# Conj 4.1 of 2608.14987: (a) parking monomials stay a basis of Postnikov-Shapiro B_G (dual of Slim_G);
# (b) direct trace comparison on Slim_G, small connected graphs
import itertools, networkx as nx, random
from networkx.generators.atlas import graph_atlas_g
P=1000003
def mul(a,b):
    r={}
    for x,c in a.items():
        for y,d in b.items():
            z=tuple(i+j for i,j in zip(x,y)); r[z]=(r.get(z,0)+c*d)%P
    return {k:v for k,v in r.items() if v}
class Sp:
    def __init__(s): s.rows={}
    def red(s,v):
        v=dict(v); co={}
        while v:
            k=max(v); 
            if k not in s.rows: return v
            c=v[k]
            for a,b in s.rows[k].items():
                n=(v.get(a,0)-c*b)%P
                if n: v[a]=n
                else: v.pop(a,None)
        return v
    def add(s,v):
        v=s.red(v)
        if not v: return False
        k=max(v); i=pow(v[k],-1,P); s.rows[k]={a:b*i%P for a,b in v.items()}; return True
def solve_trace(basis,sig,n):
    # trace of sig on span(basis): gaussian elimination with tracking
    piv={}
    def reduce(v,co):
        v=dict(v)
        while v:
            k=max(v)
            if k not in piv: return v,co
            c=v[k]; r,rc=piv[k]
            for a,b in r.items():
                m=(v.get(a,0)-c*b)%P
                if m: v[a]=m
                else: v.pop(a,None)
            co=[(x-c*y)%P for x,y in zip(co,rc)]
        return v,co
    N=len(basis)
    for i,b in enumerate(basis):
        v,co=reduce(b,[int(j==i) for j in range(N)]); k=max(v); iv=pow(v[k],-1,P); piv[k]=({a:x*iv%P for a,x in v.items()},[x*iv%P for x in co])
    t=0
    for i,b in enumerate(basis):
        w={}
        for e,c in b.items():
            f=[0]*n
            for u in range(n): f[sig[u]]=e[u]
            w[tuple(f)]=c
        v,co=reduce(w,[0]*N); assert not v
        t=(t-co[i])%P
    return t
cnt=0
for G in graph_atlas_g():
    n=G.number_of_nodes()
    if n<3 or n>6 or not nx.is_connected(G) : continue
    E=list(G.edges()); 
    if len(E)>6: continue
    un=lambda i:tuple(int(j==i) for j in range(n))
    sp=Sp(); B=[]
    for r in range(len(E)-n+2):
        for H in itertools.combinations(E,r):
            K=nx.Graph(); K.add_nodes_from(G); K.add_edges_from(e for e in E if e not in H)
            if not nx.is_connected(K): continue
            p={(0,)*n:1}
            for a,b in H: p=mul(p,{un(a):1,un(b):P-1})
            if sp.add(p): B.append(p)
    auts=[tuple(m[i] for i in range(n)) for m in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    tr={}
    for v in range(n):
        O=[u for u in range(n) if u!=v]; subs=[S for k in range(1,n) for S in itertools.combinations(O,k)]
        pf=[f for f in itertools.product(*[range(G.degree(u)) for u in O]) if all(any(f[O.index(s)]<sum(w not in S for w in G[s]) for s in S) for S in subs)]
        assert len(pf)==len(B); PF=set(pf)
        for s in auts:
            if s[v]!=v: continue
            fx=0
            for f in pf:
                d=dict(zip(O,f)); fx+=all(d[s[u]]==d[u] for u in O)
            if s not in tr: tr[s]=solve_trace(B,s,n)
            assert tr[s]==fx%P,(E,v,s,tr[s],fx)
    cnt+=1
print("graphs ok",cnt)
