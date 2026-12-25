"""Brute-force checks for the counterexample S={132,312} to Conjecture 4.6 of arXiv:2310.02499.
Forest on {0..n-1}: tuple p, p[i]=parent or -1. Everything is recomputed from the definitions."""
from itertools import product, combinations
from math import factorial
from collections import Counter
def ancs(p):
    out=[]
    for v in range(len(p)):
        a=[];u=p[v]
        while u!=-1:
            if u==v or len(a)>len(p): return None
            a.append(u);u=p[u]
        out.append(a[::-1])          # root first
    return out
def contains(A,pat):
    k=len(pat)
    for v,a in enumerate(A):
        for c in combinations(a,k-1):
            w=c+(v,)
            if all((w[i]<w[j])==(pat[i]<pat[j]) for i in range(k) for j in range(i)): return True
    return False
def good(p,A):  # leaves larger than all their ancestors
    s=set(p); return [w for w in range(len(p)) if w not in s and all(a<w for a in A[w])]
def ins(p,A):
    q=[x+1 if x>=0 else -1 for x in p]
    for v in range(-1,len(p)): yield tuple([v+1 if v>=0 else -1]+q)
    for w in good(p,A):
        r=q[:]; r[w]=0; yield tuple([q[w]]+r)
prev=None
for n in range(1,7):
    cur={};c1=c2=0;inc=Counter()
    for p in product(range(-1,n),repeat=n):
        A=ancs(p)
        if A is None: continue
        if not contains(A,(1,3,2)) and not contains(A,(3,1,2)): cur[p]=A
        c1+= not contains(A,(2,1)) and not contains(A,(3,1,2))
        c2+= not contains(A,(1,2)) and not contains(A,(1,3,2))
        if all(p[i]<i for i in range(n)): inc[n-len(set(p)-{-1})]+=1
    assert c1==c2==factorial(n)==sum(inc.values())
    assert 2*sum(k*m for k,m in inc.items())==factorial(n)*(n+1)
    if prev is not None:
        seen=set()
        for p,A in prev.items():
            g=len(good(p,A))
            for q in ins(p,A):
                assert q in cur and q not in seen       # avoids S, injective
                assert len(good(q,cur[q]))>=g-1          # loses at most one good leaf
                seen.add(q)
        print("  insertion image",len(seen))
    print(n,"f_n(S) =",len(cur),"f_n(S1)=f_n(S2)=",c1,"leaves of increasing forests",dict(inc))
    prev=cur
