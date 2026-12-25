# From the paper's definitions: psi, out-neighbours (one edge changed, psi not larger), exhaustive over all 3^10 colourings of H.
from itertools import product, combinations
from collections import deque
E=[(0,1),(0,2),(1,2),(0,3),(1,4),(2,5),(3,6),(3,4),(4,5),(5,7)]
m=len(E);k=3
deg=[sum(v in e for e in E) for v in range(8)]; assert max(deg)==3
adj=[(i,j) for i,j in combinations(range(m),2) if set(E[i])&set(E[j])]
def psi_deg(s): # formula (1), counted through neighbours u of v
    t=0
    for v in range(8):
        for a in range(k):
            d=sum(1 for i,e in enumerate(E) if v in e and s[i]==a); t+=d*(d-1)//2
    return t
P={s:sum(s[i]==s[j] for i,j in adj) for s in product(range(k),repeat=m)}
assert all(psi_deg(s)==p for s,p in P.items())          # psi = number of conflicting pairs
proper=[s for s,p in P.items() if p==0]
assert set(proper)=={s for s in P if all(s[i]!=s[j] for i,j in adj)} and proper
print("proper 3-colourings",len(proper),"; 2-colourings proper:",any(all(s[i]!=s[j] for i,j in adj) for s in product(range(2),repeat=m)))
def nb(s):
    for i in range(m):
        for a in range(k):
            if a!=s[i]: yield s[:i]+(a,)+s[i+1:]
good=set(proper);q=deque(proper)
while q:
    s=q.popleft()
    for t in nb(s):
        if t not in good and P[t]>=P[s]: good.add(t);q.append(t)
bad=set(P)-good
print("colourings",len(P),"cannot reach proper",len(bad),"psi values",{P[s] for s in bad})
def trap(i,a,u,v): # transcription of Lean trapFun
    if u<3 and v<3: return a if i in(u,v) else 1-a
    if u<3 or v<3: return 2
    if u+v==9: return 0
    if {u,v}=={3,4}: return 1
    return 1 if 7 in(u,v) else 0
T={tuple(trap(i,a,*e) for e in E) for i in range(3) for a in range(2)}
print("Lean trap set size",len(T),"inside bad",T<=bad,"closed",all(t in T for s in T for t in nb(s) if P[t]<=P[s]),
 "allowed moves per state",{sum(P[t]<=P[s] for t in nb(s)) for s in T})
