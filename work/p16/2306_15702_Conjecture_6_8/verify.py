"""Independent check of the 24-vertex counterexample (plain Python, no libraries).
Vertices: (pi, k), pi in S_3 (tuple of images), k in Z_4. g ~ g*s for s in the connection set."""
from itertools import permutations
from collections import Counter, deque
P=list(permutations(range(3)))
mul=lambda p,q: tuple(p[q[i]] for i in range(3))   # p after q
V=[(p,k) for p in P for k in range(4)]; e=(0,1,2)
r=(1,2,0); r2=mul(r,r); s=(0,2,1); t=(1,0,2)
S=[(r,0),(r2,0),(s,1),(s,3),(t,2)]
adj={v:{(mul(v[0],a),(v[1]+b)%4) for a,b in S} for v in V}
assert all(v not in adj[v] and all(v in adj[w] for w in adj[v]) for v in V)
def bfs(u):
    D={u:0};q=deque([u])
    while q:
        x=q.popleft()
        for y in adj[x]:
            if y not in D: D[y]=D[x]+1;q.append(y)
    return D
d={u:bfs(u) for u in V}
assert all(len(d[u])==24 for u in V)
n=lambda a,u,v: sum(d[x][u]<a+d[x][v] for x in V)
N=lambda a,u,v: n(a,u,v)-n(a,v,u)
print("degrees",{len(adj[v]) for v in V},"diameter",max(max(d[u].values()) for u in V))
print("NT-balanced:",all(N(0,u,v)==0 for u in V for v in V))
bad=[(a,u,v) for u in V for v in V for a in range(-6,7) if N(a,u,v)]
print("violations of ultra:",len(bad)); a,u,v=bad[0]
print("first:",a,u,v,"n_a(u,v),n_a(v,u)=",n(a,u,v),n(a,v,u),sorted(Counter(d[x][u]-d[x][v] for x in V).items()))
idx={v:i for i,v in enumerate(V)}
print("edges",sorted((idx[x],idx[y]) for x in V for y in adj[x] if idx[x]<idx[y]))
