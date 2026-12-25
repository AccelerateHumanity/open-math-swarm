import sys
from math import gcd
from itertools import product
def closed_sets(e):
    # DFS like ml.cpp
    order=[]
    for i in range(1,e//2+1): order+=[i] if 2*i==e else [i,e-i]
    st=[None]*e; st[0]=1; ins=[0]; out=[]
    def ok(v):
        if st[v]:
            for x in ins:
                for p,q in ((x,v),(v,x)):
                    if st[(p+q)%e]==0 and st[(p-q)%e]==0: return False
            return True
        for x in ins:
            for y in ins:
                s,d=(x+y)%e,(x-y)%e
                if (s==v or d==v) and st[s]==0 and st[d]==0: return False
        return True
    def rec(k):
        if k==len(order): out.append(frozenset(ins)); return
        v=order[k]
        for b in (1,0):
            st[v]=b
            if ok(v):
                if b: ins.append(v)
                rec(k+1)
                if b: ins.pop()
        st[v]=None
    rec(0); return out
e=int(sys.argv[1])
U=[u for u in range(1,e) if gcd(u,e)==1]
reps=set()
for S in closed_sets(e):
    if any(all((s+h)%e in S for s in S) for h in range(1,e)): continue
    reps.add(min(tuple(sorted(u*s%e for s in S)) for u in U))
for S in sorted(reps,key=lambda s:(len(s),s)):
    print(len(S),[s if s<=e//2 else s-e for s in S])
