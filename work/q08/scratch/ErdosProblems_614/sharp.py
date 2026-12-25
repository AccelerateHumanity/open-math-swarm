# K_{k+1} and C_k joined by one edge: n=2k+1, C(k+1,2)+k+1 edges, no (k+2)-set of min degree>=2
import itertools
for k in range(3,9):
    n=2*k+1; E=set(itertools.combinations(range(k+1),2))|{(k,k+1)}|{tuple(sorted((k+1+i,k+1+(i+1)%k))) for i in range(k)}
    adj=[set() for _ in range(n)]
    for a,b in E: adj[a].add(b); adj[b].add(a)
    ok=all(any(len(adj[v]&set(S))<=1 for v in S) for S in itertools.combinations(range(n),k+2))
    print(k,n,len(E),k*(k+1)//2+k+1,ok)
