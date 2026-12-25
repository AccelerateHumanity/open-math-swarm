# list closed S (0 in S; x+y or x-y in S) in Z/e with trivial stabiliser and S != -S, up to units; report structure
import sys
from math import gcd
def run(e,show):
    U=[u for u in range(1,e) if gcd(u,e)==1]; res=set(); bad=0
    # DFS on classes: state in/out
    st=[None]*e; st[0]=1; order=[]
    for i in range(1,e//2+1): order+= [i] if 2*i==e else [i,e-i]
    ins=[0]
    def ok(new):
        # check violated pairs
        for x in ins:
            for y in ins:
                if st[(x+y)%e]==0 and st[(x-y)%e]==0: return False
        return True
    def rec(k):
        if k==len(order):
            S=tuple(sorted(ins)); 
            if any(all((s+h)%e in SS for s in S) for h in range(1,e) for SS in [set(S)]): return
            A=[s for s in S if (-s)%e not in S]
            if A: res.add(min(tuple(sorted(u*s%e for s in S)) for u in U))
            return
        i=order[k]
        for b in (0,1):
            st[i]=b
            if b: ins.append(i)
            if ok(i): rec(k+1)
            if b: ins.pop()
        st[i]=None
    rec(0)
    for S in sorted(res,key=lambda s:(len(s),s)):
        A=[s for s in S if (-s)%e not in S]
        if show or len(A)!=1: print(e,len(S),"A=",A,"T=",[t if t<=e//2 else t-e for t in S if (-t)%e in S])
    print("e",e,"count",len(res),flush=True)
for e in map(int,sys.argv[1:]): run(e,True)
