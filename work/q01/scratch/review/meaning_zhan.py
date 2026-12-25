import re,sys
from collections import deque
t=open('/home/user/open-math-swarm/work/q01/lean/Arxiv_2402_04572_ThomassenChord/Zhan.lean').read()
big=int(re.search(r'def big : ℕ := (0x[0-9a-f]+)',t)[1],16)
n=62
A=[[j for j in range(n) if big>>(62*i+j)&1] for i in range(n)]
assert big>>(62*62)==0
assert all(i in A[j] and i!=j for i in range(n) for j in A[i])
print('edges',sum(map(len,A))//2)
print([A[v] for v in range(37,62)])
assert all(i+1 in A[i] for i in range(36))
print('degs path',[len(A[i]) for i in range(37)])
print('outside nbrs',[[w for w in A[i] if w>36] for i in range(37)])
print('0~36',36 in A[0])
for s in range(-1,n):
    r=1 if s==0 else 0; seen={r};q=[r]
    while q:
        a=q.pop()
        for b in A[a]:
            if b!=s and b not in seen: seen.add(b);q.append(b)
    assert len(seen)==n-(s>=0)
from collections import Counter
c=Counter();sys.setrecursionlimit(1000)
def go(v,M,l):
    if v==36: c[l]+=1;return
    for w in A[v]:
        if not M>>w&1: go(w,M|1<<w,l+1)
go(0,1,0)
print('2-connected; paths',sum(c.values()),'max len',max(c),c[max(c)])
