"""Check of the two-valued theorem: mu(a,b) computed (i) from the recursion and
(ii) from signed interval covers, for all forests S on m nodes and all n."""
import sys
from collections import Counter
from functools import lru_cache
M=int(sys.argv[1])
def forests(m):
    def rec(A):
        p=len(A)
        if p==m: yield tuple(A);return
        a=p
        while True:
            yield from rec(A+[a])
            if a==0:break
            a=A[a-1]
    return rec([])
def cover_sum(U,I):
    """signed number of subfamilies of I (list of frozensets) with union exactly U; members lie in U"""
    U=frozenset(U)
    if not U: return 1 if not I else 0
    u=min(U); J=[i for i in I if u in i]
    if not J: return 0
    if len(J)==1:
        K=J[0]; R=U-K
        return -cover_sum(R,[i&R for i in I if i is not K])
    big=max(J,key=max)
    return cover_sum(U,[i for i in I if i is not big])
st=Counter()
for m in range(2,M+1):
    for A in forests(m):
        ups=[]
        for s in range(1<<m):
            if all(not s>>p&1 or all(s>>q&1 for q in range(A[p],p)) for p in range(m)): ups.append(s)
        cnt={s:tuple(bin(s&((2<<k)-1)).count('1') for k in range(m)) for s in ups}
        for n in range(1,m):
            P=sorted((s for s in ups if bin(s).count('1')==n),key=lambda s:-sum(cnt[s]))
            le=lambda a,b:all(x>=y for x,y in zip(cnt[a],cnt[b]))
            for a in P:
                up=[b for b in P if le(a,b)]
                mu={}
                for b in up: mu[b]=1 if b==a else -sum(mu[z] for z in up if z!=b and z in mu and le(z,b))
                ats=[c for c in up if c!=a and not any(z not in(a,c) and le(z,c) for z in up)]
                sup={c:frozenset(k for k in range(m) if cnt[c][k]!=cnt[a][k]) for c in ats}
                for c in ats:
                    I=sup[c]; assert max(I)-min(I)+1==len(I) and all(cnt[a][k]-cnt[c][k]==1 for k in I)
                for b in up:
                    D=[x-y for x,y in zip(cnt[a],cnt[b])]
                    I=[sup[c] for c in ats if le(c,b)]
                    f=0 if max(D)>1 else cover_sum([k for k in range(m) if D[k]],I)
                    assert f==mu[b],(A,n,a,b,f,mu[b]); st[f]+=1
    print(m,dict(st),flush=True)
