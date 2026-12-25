"""Independent brute force: induced P_9 vertex sets in the blow-up H(t) of C_10 (H exactly as in solution.lean),
testing every 9-subset, by definition (no path enumeration)."""
from itertools import combinations
def H(t):
    V=[('l',i) for i in range(5)]+[('r',j,s) for j in range(5) for s in range(t)]
    E={frozenset((('l',i),('r',j,s))) for i in range(5) for j in (i,(i+1)%5) for s in range(t)}
    return V,E
def is_path(S,adj):
    k=len(S); m=0
    for v in S:
        m|=1<<v
    d=[bin(adj[v]&m).count('1') for v in S]
    if max(d)>2 or sum(d)!=2*(k-1): return False
    seen=1<<S[0]
    while True:
        n=seen
        for v in S:
            if seen>>v&1: n|=adj[v]&m
        if n==seen: return seen==m
        seen=n
for t in (1,2,3):
    V,E=H(t); ix={v:i for i,v in enumerate(V)}; adj=[0]*len(V)
    for e in E:
        a,b=e; adj[ix[a]]|=1<<ix[b]; adj[ix[b]]|=1<<ix[a]
    c=sum(is_path(S,adj) for S in combinations(range(len(V)),9))
    print("t",t,"edges",len(E),"induced P9",c,"lower 5t^5",5*t**5,"conjectured 4t^5",4*t**5)
