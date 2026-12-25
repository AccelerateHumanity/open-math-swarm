"""Checks the construction of writeup.md directly from the definitions:
all labelled isolate-free H on 2..6 vertices. Exits with an error on any failure."""
from itertools import combinations
def gdom(nb, S, n):
    full=(1<<n)-1
    for v in range(n):
        if S>>v&1: continue
        if not nb[v]&S or not (full&~nb[v]&~(1<<v))&S: return False
    return True
for k in range(2,7):
    pairs=list(combinations(range(k),2)); cnt=0
    for m in range(1<<len(pairs)):
        E={p for t,p in enumerate(pairs) if m>>t&1}
        adj=lambda i,j:(min(i,j),max(i,j)) in E
        if any(all(not adj(i,j) for j in range(k)) for i in range(k)): continue
        W=[(i,j) for i in range(k) for j in range(k) if not adj(i,j)]
        s=k+len(W); n=2*s; nb=[0]*n; cls=[0]*k
        def edge(x,y): nb[x]|=1<<y; nb[y]|=1<<x
        for c in (0,1):
            for i in range(k):
                cls[i]|=1<<(c*s+i)
                for j in range(i): edge(c*s+i,c*s+j)
            for t,(i,j) in enumerate(W):
                w=c*s+k+t; L=[l for l in range(k) if l not in(i,j)]
                for l in L: edge(w,c*s+l)
                cls[L[0]]|=1<<w
        assert sum(cls)==(1<<n)-1
        assert not any(gdom(nb,A,n) for A in cls)
        for i,j in pairs: assert gdom(nb,cls[i]|cls[j],n)==adj(i,j)
        cnt+=1
    print(k,cnt,"ok",flush=True)
