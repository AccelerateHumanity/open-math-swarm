"""Independent recheck (review, PROOF part). No shared code with verify.py / solution.lean."""
from itertools import combinations_with_replacement as cwr
B={0,4,12}
def sums(t,m):
    r=0                         # bitmask of nonempty subset sums mod m
    full=(1<<m)-1
    for a in t:
        s=r|1
        r|=((s<<a)|(s>>(m-a)))&full if a else s
    return {i for i in range(m) if r>>i&1}
# 1. every 5-multiset in Z_16 has a nonempty subset sum in B
ms=list(cwr(range(16),5)); bad=[t for t in ms if not sums(t,16)&B]
print("Z16 5-multisets",len(ms),"avoiding B:",len(bad))
print("Z16 4-multisets avoiding B:",sum(not sums(t,16)&B for t in cwr(range(16),4)))
# 2. direct search in Z_80 (no reduction): grow the set of nonempty subset sums inside A
A=[x for x in range(80) if x%16 not in B]; AS=set(A)
print("|A| =",len(A),"bound",4*80/5)
cnt=[0]*6
def dfs(start,S,k):
    cnt[k]+=1
    if k==5: return
    for i in range(start,len(A)):
        a=A[i]; N={(s+a)%80 for s in S}
        if N<=AS: dfs(i,S|N|{a},k+1)
dfs(0,frozenset(),0); print("Z80 multisets with cube in A, by size 0..5:",cnt)
# 3. residue patterns mod 4 with no two disjoint nonempty zero-sum subsets
def ok(t):
    z=[m for m in range(1,32) if sum(t[i] for i in range(5) if m>>i&1)%4==0]
    return not any(p&q==0 for p in z for q in z)
print("patterns:",[t for t in cwr(range(4),5) if ok(t)])
# 4. Conjecture 3 (d=5): A contains no {x,2x,3x,4x}; even no {x,2x,4x}
print("x with x,2x,4x in A:",[x for x in range(80) if {x,2*x%80,4*x%80}<=AS])
