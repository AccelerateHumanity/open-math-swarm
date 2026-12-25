"""Independent check: Cayley graph of S3 x Z4 and the graph in solution.lean."""
import re, os
from itertools import permutations
from collections import deque, Counter
def bfs(adj):
    D=[]
    for s in range(len(adj)):
        d={s:0}; q=deque([s])
        while q:
            y=q.popleft()
            for z in adj[y]:
                if z not in d: d[z]=d[y]+1; q.append(z)
        D.append([d[i] for i in range(len(adj))])   # KeyError if disconnected
    return D
def n(D,a,u,v): return sum(D[x][u]<a+D[x][v] for x in range(len(D)))
def report(name,adj):
    N=len(adj)
    assert all(i not in adj[i] and all(i in adj[j] for j in adj[i]) for i in range(N))
    D=bfs(adj)
    bal=all(n(D,0,u,v)==n(D,0,v,u) for u in range(N) for v in range(N))
    bad={a:sum(n(D,a,u,v)!=n(D,a,v,u) for u in range(N) for v in range(N)) for a in range(-6,7)}
    print(name,"n",N,"degrees",{len(s) for s in adj},"diam",max(map(max,D)),"NT-balanced",bal,"failing ordered pairs by a",bad)
    return D
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","solution.lean")).read()
nbr=eval(re.search(r"def nbr : List ℕ := (\[.*?\])",src).group(1))
rows=eval(re.search(r"def distRow : List ℕ := (\[.*?\])",src).group(1))
L=[{j for j in range(24) if m>>j&1} for m in nbr]
DL=report("Lean graph",L)
print("Lean table = BFS distances:",all(rows[u]//8**v%8==DL[u][v] for u in range(24) for v in range(24)))
print("n_2(0,14), n_2(14,0):",n(DL,2,0,14),n(DL,2,14,0))
P=list(permutations(range(3))); E=[(p,z) for p in P for z in range(4)]; I={e:i for i,e in enumerate(E)}
r=(1,2,0); ri=(2,0,1); s=(0,2,1); t=(1,0,2)
S=[(r,0),(ri,0),(s,1),(s,3),(t,2)]
for nm,mul in(("pq=p after q",lambda p,q:tuple(p[q[i]] for i in range(3))),("pq=q after p",lambda p,q:tuple(q[p[i]] for i in range(3)))):
    C=[{I[(mul(p,c),(z+k)%4)] for c,k in S} for p,z in E]
    D=report("Cayley "+nm,C)
    u=I[((0,1,2),0)]; v=I[(r,2)]
    print(sorted(Counter(D[x][u]-D[x][v] for x in range(24)).items()),"n_2",n(D,2,u,v),n(D,2,v,u))
    import networkx as nx
    f=lambda A:nx.Graph([(i,j) for i in range(24) for j in A[i]])
    print("isomorphic to Lean graph:",nx.is_isomorphic(f(C),f(L)))
