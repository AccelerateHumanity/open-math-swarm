"""Independent recomputation for the PROOF review (does not import verify.py).
Potential is computed from scratch for every recolouring, by definition."""
from itertools import product, combinations
from collections import deque, Counter
E=[(0,1),(0,2),(1,2),(0,3),(1,4),(2,5),(3,6),(3,4),(4,5),(5,7)]
m=len(E); inc=[[k for k,e in enumerate(E) if v in e] for v in range(8)]
psi=lambda s: sum(c*(c-1)//2 for v in range(8) for c in Counter(s[k] for k in inc[v]).values())
proper=lambda s: all(s[a]!=s[b] for a,b in combinations(range(m),2) if set(E[a])&set(E[b]))
def moves(s):
    p=psi(s)
    for k in range(m):
        for c in range(3):
            if c!=s[k]:
                t=s[:k]+(c,)+s[k+1:]
                if psi(t)<=p: yield t
def trapfun(i,a,u,v):   # literal transcription of the Lean trapFun
    if u<3 and v<3: return a if i in(u,v) else 1-a
    if u<3 or v<3: return 2
    if u+v==9: return 0
    if {u,v}=={3,4}: return 1
    return 1 if 7 in(u,v) else 0
trap={(i,a):tuple(trapfun(i,a,u,v) for u,v in E) for i in range(3) for a in range(2)}
inv={s:k for k,s in trap.items()}
print("degrees",[len(x) for x in inc],"distinct trapped",len(inv))
for k,s in trap.items():
    print(k,s,"psi",psi(s),"proper",proper(s),"moves ->",sorted(inv.get(t,"OUT") for t in moves(s)))
def good(u,v):
    u,v=min(u,v),max(u,v)
    return 2 if (u,v) in[(0,1),(2,5),(3,4)] else 0 if (u,v) in[(1,2),(0,3),(4,5)] else 1
print("goodFun proper:",proper(tuple(good(*e) for e in E)))
# increments of all 20 recolourings of the six colourings
print("increments",{k:sorted(Counter(psi(s[:j]+(c,)+s[j+1:])-psi(s) for j in range(m) for c in range(3) if c!=s[j]).items()) for k,s in trap.items()})
# all colourings: which cannot reach a proper one (reverse BFS from proper ones)
P={s:psi(s) for s in product(range(3),repeat=m)}
assert all((q==0)==proper(s) for s,q in P.items())
seen={s for s,q in P.items() if q==0}; print("proper 3-edge-colourings",len(seen)); Q=deque(seen)
while Q:
    s=Q.popleft()
    for k in range(m):
        for c in range(3):
            t=s[:k]+(c,)+s[k+1:]
            if t not in seen and P[t]>=P[s]: seen.add(t); Q.append(t)
bad=set(P)-seen
print("colourings",len(P),"cannot reach proper",len(bad),"psi values",Counter(P[s] for s in bad))
from itertools import permutations
print("equal to colour-permuted traps:",bad=={tuple(p[c] for c in s) for s in inv for p in permutations(range(3))})
