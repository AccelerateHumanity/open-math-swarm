"""Independent check for n=4 (no search tree): all multisets of 4 colour-multisets with k colours whose facet colourings cancel mod 2
(meet in the middle), then all perfect matchings of equal facets are tried for connectedness."""
from itertools import combinations_with_replacement as cwr
from collections import defaultdict
def matchings(L):
    if not L: yield []; return
    for j in range(1,len(L)):
        if L[j][0]==L[0][0]:
            for m in matchings(L[1:j]+L[j+1:]): yield [(L[0][1],L[j][1])]+m
def conn(ps):
    L=sorted((p[:i]+p[i+1:],s) for s,p in enumerate(ps) for i in range(5))
    for m in matchings(L):
        seen={0}
        for _ in ps:
            for a,b in m:
                if a in seen or b in seen: seen|={a,b}
        if len(seen)==len(ps): return True
    return False
for k in (6,7,8):
    T=list(cwr(range(k),5)); fs=[]
    for p in T:
        s=set()
        for i in range(5): s^={p[:i]+p[i+1:]}
        fs.append(frozenset(s))
    H=defaultdict(list)
    for a,b in cwr(range(len(T)),2): H[fs[a]^fs[b]].append((a,b))
    n=0;ok=False
    for L in H.values():
        for x,y in cwr(L,2):
            ps=[T[i] for i in x+y]
            if len(set(sum(ps,())))==k:
                n+=1
                if conn(ps): ok=True;break
        if ok: break
    print("n=4 k=%d"%k,"EXISTS" if ok else "none","candidates",n,flush=True)
