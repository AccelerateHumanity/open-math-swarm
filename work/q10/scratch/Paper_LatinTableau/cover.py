# proportion of diagrams inside an n x n box (all rows>0 not required) whose CDS splits in <=2 near-constant runs; and tail-after-4 criterion
from itertools import combinations_with_replacement as C
from collections import Counter
def cds(l):
    h=len(l); W=l[0]; pts={}
    for i in range(h+1):
        for j in range(W+1):
            u=sum(max(0,x-j) for x in l[i:]); pts[i+j]=min(pts.get(i+j,9**9),u)
    n=max(h,W); S=[min(k*d+u for d,u in pts.items()) for k in range(n+1)]
    return [S[k+1]-S[k] for k in range(n)]
def runs(d):
    c=1;s=d[0]
    for x in d:
        if s-x>1:c+=1;s=x
    return c
for n in range(3,10):
    t=Counter()
    for l in C(range(n,-1,-1),n):
        l=[x for x in l if x]
        if not l: continue
        d=cds(l); assert all(a>=b for a,b in zip(d,d[1:]))
        t['all']+=1; t['two']+=runs(d)<=2; t['first4+tail']+=len(d)<=4 or d[4]-d[-1]<=1
        t['either']+= runs(d)<=2 or len(d)<=4 or d[4]-d[-1]<=1
    print(n,dict(t),flush=True)
