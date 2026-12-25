"""Independent check of the published tree counterexample to Conjecture 2 (Schubr):
host = spider with arms 3,6,6,8,9; add k arms of length 5; print Grundy values."""
import sys
from functools import lru_cache
sys.setrecursionlimit(10**6)
P=[0,1]
for n in range(2,60):
    s={P[n-2]}|{P[i-1]^P[n-i-2] for i in range(1,n-1)}
    m=0
    while m in s:m+=1
    P.append(m)
def norm(a):               # arms: sorted tuple; leaf-pair lemma reduces leaves to 0,1,2
    a=sorted(x for x in a if x); l=a.count(1)
    if l>2: a=a[l-(2-l%2):]
    return tuple(a)
memo={}
def g(a):
    if a in memo:return memo[a]
    tot=0;hub=0
    for x in a: tot^=P[x];hub^=P[x-1]
    s={hub}
    for x in set(a):
        r=list(a);r.remove(x)
        s.add(tot^P[x]^(P[x-2] if x>1 else 0))       # vertex next to the hub: hub deleted
        for pos in range(2,x+1):                      # distance pos from hub
            s.add(g(norm(r+[pos-2]))^(P[x-pos-1] if x>pos else 0))
    m=0
    while m in s:m+=1
    memo[a]=m;return m
if __name__=="__main__":
    K=int(sys.argv[1])
    for k in range(K+1): print(k,g(norm([3,6,6,8,9]+[5]*k)),len(memo),flush=True)
