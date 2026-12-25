# psi_sq(G)+psi_sq(co-G) <= n+2, exhaustive over atlas graphs n<=6 (and random n=7)
import networkx as nx, sys
from networkx.generators.atlas import graph_atlas_g
def psi(n,adj):
    best=0
    # enumerate partial set partitions
    def rec(i,col,k):
        nonlocal best
        if k+(n-i)<=best: return
        if i==n:
            for v in range(n):
                if col[v]<0: continue
                N=[u for u in range(n) if (u==v or adj[v]>>u&1) and col[u]>=0]
                if 2*sum(col[u]==col[v] for u in N)<len(N): return
            best=max(best,k); return
        for c in range(k,-2,-1):
            col[i]=c; rec(i+1,col,max(k,c+1))
        col[i]=-1
    rec(0,[-1]*n,0); return best
mx={}
for G in graph_atlas_g():
    n=len(G)
    if n<2: continue
    a=[sum(1<<u for u in G[v]) for v in range(n)]; full=(1<<n)-1
    b=[full&~a[v]&~(1<<v) for v in range(n)]
    s=psi(n,a)+psi(n,b)-n; mx.setdefault(n,{}); mx[n][s]=mx[n].get(s,0)+1
print(mx)
