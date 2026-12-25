"""Independent check (different code, bitmask-free): from an independent 14-set of C5 [] H the attacker wins within 8 attacks."""
import sys, random
from functools import lru_cache
def dec(s):
    n=ord(s[0])-63;k=0;a=[set() for _ in range(n)]
    for j in range(1,n):
        for i in range(j):
            if (ord(s[1+k//6])-63)>>(5-k%6)&1:a[i].add(j);a[j].add(i)
            k+=1
    return a
C5=[{(i+1)%5,(i-1)%5} for i in range(5)]
for h in ['H?bDJqU','I?bDJrUZO','I?qdRI\\Mo','ICQeK\\wpg']:
    H=dec(h); V=[(g,x) for g in range(5) for x in range(len(H))]
    A={(g,x):frozenset([(q,x) for q in C5[g]]+[(g,y) for y in H[x]]) for g,x in V}
    rnd=random.Random(7); I=set(); it=0; tabu={}
    while len(I)<14:
        it+=1; c=[v for v in V if v not in I and tabu.get(v,0)<it]
        if not c: continue
        m=min(len(A[v]&I) for v in c); v=rnd.choice([v for v in c if len(A[v]&I)==m])
        for u in A[v]&I: I.discard(u); tabu[u]=it+6
        I.add(v)
    assert len(I)==14 and all(not(A[v]&I) for v in I)
    @lru_cache(None)
    def win(D,d):
        if d==0:return False
        o=sorted((v for v in V if v not in D),key=lambda v:len(A[v]&D))
        if not A[o[0]]&D:return True
        return d>1 and any(all(win(D-{u}|{v},d-1) for u in A[v]&D) for v in o)
    r=next((d for d in range(1,9) if win(frozenset(I),d)),None)
    print(h,"attacker wins within",r)
