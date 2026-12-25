from itertools import permutations, combinations
from tc import enum
import sys
def cyc(N,comm):
    P=list(permutations(range(N),3)); g={}
    for t in P:
        if t not in g: g[t]=len(set(map(abs,g.values())))+1; g[t[::-1]]=-g[t]
    n=max(g.values())
    rel=[[g[a,b,c],g[d,a,c],-g[c,d,b]] for a,b,c,d in permutations(range(N),4)]
    if comm:
        for a in P:
            for b in P:
                if not set(a)&set(b) and g[a]>0 and g[b]>0 and a<b: rel.append([g[a],g[b],-g[a],-g[b]])
    H=[[g[t]] for t in P if g[t]>0 and max(t)<N-1]
    return enum(n,rel,H,400000)
def sgrp(M,v4=True):
    E=list(combinations(range(M),2)); g={frozenset(e):i+1 for i,e in enumerate(E)}
    s=lambda a,b:g[frozenset((a,b))]
    rel=[[x,x] for x in g.values()]
    for e in E:
        for f in E:
            if e<f and not set(e)&set(f): rel.append([s(*e),s(*f)]*2)
    if v4:
        for i,j,k,l in permutations(range(M),4):
            if i==min(i,j,k,l): rel.append([s(i,j),s(k,l),s(i,k),s(j,l),s(i,l),s(j,k)])
    H=[[s(*e)] for e in E if M-1 not in e]
    return enum(len(E),rel,H,400000)
for M in (4,5,6,7): print("s-group",M,sgrp(M),flush=True)
print("cyc6 comm",cyc(6,1),flush=True)
print("cyc7 comm",cyc(7,1),flush=True)
