"""Checks the reach lemma (Lemma D) and each branch of the case analysis exactly as written, m=4..9."""
import sys; sys.setrecursionlimit(10000)
from chars import parts
import io,contextlib
src=open(__file__.replace("cases.py","verify.py")).read().split("def part1")[0]; exec(src)
def bad(mu,k): return len(mu)==k-2 and mu[-1]>=5
reach=set(T3)
for m in range(4,10):
    n=N(m); P=list(parts(n)); n1=N(m-1); n2=N(m-2)
    reach={l for l in P if any(v in reach for v in rem(l,m))}
    E=[mu for mu in P if dom(mu,stair(m)) and mu[0]<=n-2 and not bad(mu,m)]
    print(m,"Lemma D failures:",[x for x in E if x not in reach],end=" ")
    if m<6: print(); continue
    err=[]
    exc={(n,),(n-1,1),(n-2,2),(1,)*n}
    ex=lambda k:{(k,),(k-1,1),(k-2,2),(1,)*k}
    for l in P:
        if l in exc: continue
        mu=conj(l)
        if dom(mu,stair(m)) and not bad(mu,m): continue     # case 1
        if l[0]>=m:                                          # case 3
            if not any(e not in ex(n1) for e in rem(l,m)): err.append(l)
        else:                                                # cases 2 and 4
            if sum(l[:4])<2*m+1: err.append(l)
            if m>=7:
                # reading-order nu: rows filled greedily; some row of l/nu has >=2 cells; eta_1<=m-1<n2-2
                left=2*m-1; r=[]
                for x in l: t=min(x,left); left-=t; r.append(x-t)
                if max(r)<2 or l[0]>n2-3: err.append(l)
    print("case failures:",err)
