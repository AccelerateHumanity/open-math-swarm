"""Independent recheck (PROOF reviewer).
A: counting lemma C*s!*prod r_i! = s*(N-1)! by brute force, for all owner maps/sizes, small N.
B: enumerate all forests; play each from an arbitrary children-first order as a history-only strategy
   against EVERY multiset and EVERY reveal choice; compare winners with k^d*T/binom.
C: max over deterministic searchers of #multisets beaten under the min-index rule is <= k^d."""
import itertools as it, random, math
from functools import lru_cache
from math import factorial as f, comb
random.seed(1)
def acyc(step):  # step[v] = next vertex or None
    for v in range(len(step)):
        x=v; c=0
        while x is not None:
            x=step[x]; c+=1
            if c>len(step): return False
    return True
# A
cases=0
for N in range(1,6):
    for I in range(0,4):
        for beta in it.combinations_with_replacement(range(N),I):
            cnt={}
            for p in it.product([None,*range(I)],repeat=N):
                if acyc([None if i is None else beta[i] for i in p]):
                    r=tuple(p.count(i) for i in range(I)); cnt[r]=cnt.get(r,0)+1
            for r in it.product(range(N+1),repeat=I):
                s=N-sum(r)
                if s<0: continue
                assert cnt.get(r,0)*f(s)*math.prod(map(f,r))==s*f(N-1),(N,beta,r); cases+=1
print("A ok, cases",cases)
# B
def forests(n,d,k):
    V=n+d
    def rec(j,q):
        if j==d:
            if acyc([None if a is None else n+a for a in q]): yield tuple(q)
            return
        free=[v for v in range(V) if q[v] is None and v!=n+j]
        for S in it.combinations(free,k):
            for v in S:q[v]=j
            yield from rec(j+1,q)
            for v in S:q[v]=None
    yield from rec(0,[None]*V)
def order(q,n,d):
    done=[];left=list(range(d));random.shuffle(left)
    while left:
        for j in left:
            if all(q[n+i]!=j for i in left): done.append(j);left.remove(j);break
        else: raise Exception
    return done
def wins(q,n,d,o,m):
    ch=[[v for v in range(n+d) if q[v]==j] for j in range(d)]
    def go(t,found,r):
        if t==d: return True
        j=o[t]; Q={v if v<n else found[v-n] for v in ch[j]}
        C=[b for b in Q if r[b]]
        if not C: return False
        for b in C:
            r2=list(r);r2[b]-=1
            if not go(t+1,{**found,j:b},r2): return False
        return True
    return go(0,{},[m.count(b) for b in range(n)])
for n,d,k in [(1,3,1),(2,2,1),(3,2,2),(4,2,2),(5,2,3),(6,2,3),(4,3,2),(5,3,2),(5,4,2),(7,3,3),(7,2,4)]:
    F=list(forests(n,d,k)); T=len(F); s=n-d*(k-1)
    assert T*f(s)*f(k)**d==s*f(n+d-1)
    # sample forests only if huge (then test proportion is not exact): keep full enumeration, sample multisets
    ms=list(it.combinations_with_replacement(range(n),d))
    if T*len(ms)>3e6:
        types={}
        for m in ms: types.setdefault(tuple(sorted(m.count(b) for b in set(m))),m)
        ms=list(types.values())
    O=[order(q,n,d) for q in F]
    W={sum(wins(q,n,d,o,m) for q,o in zip(F,O)) for m in ms}
    print("B",(n,d,k),"T",T,"multisets",len(ms),"winners",W,"expected",k**d*T/comb(n+d-1,d),flush=True)
    assert len(W)==1 and W.pop()*comb(n+d-1,d)==k**d*T
# C
for n,d,k in [(3,2,2),(4,2,2),(4,3,2),(5,2,3),(3,3,2),(2,4,2)]:
    @lru_cache(None)
    def best(S):
        if not next(iter(S)): return len(S)
        b=0
        for Q in it.combinations(range(n),k):
            parts={}
            for r in S:
                c=[x for x in r if x in Q]
                if c:
                    l=list(r);l.remove(min(c));parts.setdefault(min(c),set()).add(tuple(l))
            b=max(b,sum(best(frozenset(P)) for P in parts.values()))
        return b
    v=best(frozenset(it.combinations_with_replacement(range(n),d)))
    print("C",(n,d,k),"best",v,"k^d",k**d); assert v<=k**d
print("ALL OK")
