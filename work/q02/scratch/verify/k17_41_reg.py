# sanity check of Step 1: regular orbits on (k+1)-tuples >= |Omega| when base size <= k
from itertools import permutations,combinations
from math import factorial
def act(n,pts,img,even):
    idx={p:i for i,p in enumerate(pts)}; s=set()
    for g in permutations(range(n)):
        if even and sum(g[i]>g[j] for i in range(n) for j in range(i+1,n))%2: continue
        s.add(tuple(idx[img(p,g)] for p in pts))
    return list(s)
def reg(G,N,kmax):
    # number of regular orbits via subgroup-chain recursion on pointwise stabilisers
    from functools import lru_cache
    out=[]
    @lru_cache(None)
    def f(H,k):
        if len(H)==1: return N**k
        if k==0: return 0
        return sum(f(tuple(g for g in H if g[p]==p),k-1) for p in range(N))
    G=tuple(sorted(G))
    return [f(G,k)//len(G) for k in range(1,kmax+1)]
def show(name,G,N,kmax):
    r=reg(G,N,kmax); b=next(i+1 for i,x in enumerate(r) if x)
    print(name,"|G|",len(G),"deg",N,"base",b,"Reg",r,"ok",all(r[k]>=N for k in range(b,kmax)))
for ev in (1,0):
    show("n=5 points, stabiliser S4/A4",act(5,list(range(5)),lambda p,g:g[p],ev),5,7)
    P=[frozenset(c) for c in combinations(range(5),2)]
    show("n=5 pairs",act(5,P,lambda p,g:frozenset(g[x] for x in p),ev),10,7)
    P=list({frozenset([frozenset(c),frozenset(range(6))-frozenset(c)]) for c in combinations(range(6),3)})
    show("n=6 S3wrS2",act(6,P,lambda p,g:frozenset(frozenset(g[x] for x in b) for b in p),ev),10,7)
P=list({frozenset([frozenset(c),frozenset(range(8))-frozenset(c)]) for c in combinations(range(8),4)})
show("S8 S4wrS2",act(8,P,lambda p,g:frozenset(frozenset(g[x] for x in b) for b in p),0),35,7)
