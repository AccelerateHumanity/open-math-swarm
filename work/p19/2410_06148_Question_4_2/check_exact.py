"""Exact step: H Delta-regular, Delta>=2. Claim: no 2-colouring of K_n (balanced or not) has copies of both
signs while all copies satisfy |c|>=2 Delta.  (Delta=1: the only such colourings are +-(two cliques).)
SAT check for n=6,7 (all regular H) and n=8, Delta=1,2."""
import itertools, networkx as nx, sys
from pysat.solvers import Cadical153
def regular(n,d):
    out=[]; E=list(itertools.combinations(range(n),2)); adj=[0]*n; cur=[]
    def rec(i):
        if i==len(E):
            if all(x==d for x in adj):
                G=nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(cur)
                if not any(nx.is_isomorphic(G,F) for F in out): out.append(G)
            return
        a,b=E[i]
        if a>0 and any(adj[x]!=d for x in range(a)): return
        if adj[a]<d and adj[b]<d:
            adj[a]+=1;adj[b]+=1;cur.append(E[i]);rec(i+1);cur.pop();adj[a]-=1;adj[b]-=1
        rec(i+1)
    rec(0); return out
def copies(G,n):
    return {frozenset(tuple(sorted((p[a],p[b]))) for a,b in G.edges) for p in itertools.permutations(range(n))}
def test(G,n,d,extra=None):
    var={e:i+1 for i,e in enumerate(itertools.combinations(range(n),2))}
    C=copies(G,n); m=n*d//2; s=Cadical153()
    lo=[k for k in range(m+1) if 2*k-m<=-2*d]; hi=[k for k in range(m+1) if 2*k-m>=2*d]
    if not lo: return len(C),"no value -2Delta possible"
    # copy X is 'high' or 'low': aux h: h -> red>=hi[0]; -h -> red<=lo[-1]
    N=len(var)
    for X in C:
        N+=1; L=[var[e] for e in X]
        for S in itertools.combinations(L,m-hi[0]+1): s.add_clause([-N]+list(S))
        for S in itertools.combinations(L,lo[-1]+1): s.add_clause([N]+[-x for x in S])
    first=[len(var)+1+i for i in range(len(C))]
    s.add_clause(first); s.add_clause([-x for x in first])
    cnt=0; bad=0
    while s.solve():
        cnt+=1; M=s.get_model()[:len(var)]
        if d>1: return len(C),"COUNTEREXAMPLE",M
        col={e:(1 if M[v-1]>0 else -1) for e,v in var.items()}
        c=lambda a,b: col[tuple(sorted((a,b)))]
        if any(c(p,q)*c(r,t)!=c(p,r)*c(q,t) for p,q,r,t in itertools.permutations(range(n),4)): bad+=1
        s.add_clause([-x for x in M])
        if cnt>5000: break
    return len(C),"solutions",cnt,"not two-clique",bad,"balanced", None
for n,ds in ((4,(1,2)),(6,(1,2,3,4)),(7,(2,4)),(8,(1,2))):
    for d in ds:
        for G in regular(n,d): print(n,d,sorted(len(x) for x in nx.connected_components(G)),test(G,n,d),flush=True)
