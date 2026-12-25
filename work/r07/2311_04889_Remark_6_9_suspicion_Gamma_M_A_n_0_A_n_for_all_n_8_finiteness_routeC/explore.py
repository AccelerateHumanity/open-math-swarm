from itertools import permutations
from tc import enum
print("S3",enum(2,[[1,1],[2,2],[1,2]*3],[]))
for N in (4,5):
    P=list(permutations(range(N),3)); g={}
    for t in P:
        if t not in g: g[t]=len(set(map(abs,g.values())))+1; g[t[::-1]]=-g[t]
    n=max(g.values())
    rel=[[g[a,b,c],g[d,a,c],-g[c,d,b]] for a,b,c,d in permutations(range(N),4)]
    print(N,"plain",enum(n,rel,[],300000))
    print(N,"cyclic", enum(n,rel+[[g[a,b,c],-g[b,c,a]] for a,b,c in P],[],300000))
