# Brute force espr straight from the paper's definition over ALL bipartite graphs (connected or not), n<=6,
# and over connected ones; compare with n^4/8 - n^2 <= max <= n^4/8.
# Second convention: comparisons between different components are discarded (both distances must be finite).
from itertools import combinations
INF=99
def dist(n,E):
    d=[[0 if i==j else INF for j in range(n)] for i in range(n)]
    for u,v in E: d[u][v]=d[v][u]=1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if d[i][k]+d[k][j]<d[i][j]: d[i][j]=d[i][k]+d[k][j]
    return d
def espr(n,E,d,fin=False):
    N=[[sum(1 for z in range(n) if d[z][a]<d[z][b] and (not fin or d[z][b]<INF)) for b in range(n)] for a in range(n)]
    return sum(N[x][u]+N[x][v] for u,v in E for x in range(n) if x!=u and x!=v)
for n in range(1,8):
    al=co=fi=0
    # every bipartite graph is, up to relabelling, a subgraph of K_{k,n-k} on the first k / last n-k labels
    for k in range(n//2+1):
        P=[(i,j) for i in range(k) for j in range(k,n)]
        for m in range(1<<len(P)):
            E=[P[i] for i in range(len(P)) if m>>i&1]
            d=dist(n,E); s=espr(n,E,d); al=max(al,s); fi=max(fi,espr(n,E,d,True))
            if max(map(max,d))<INF: co=max(co,s)
    q=n*n//4
    print(n,"max all",al,"connected",co,"finite-only convention",fi,"2q(q-1)",2*q*(q-1),"bounds",n**4/8-n*n,n**4/8, n**4/8-n*n<=co<=al<=n**4/8, flush=True)
