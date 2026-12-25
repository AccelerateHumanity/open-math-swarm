"""Independent recheck (integers as words, bit-level BFS) of the facts used in the Lean proof.
Words: tuples of 0/1. Zeros = floor(n/2). Also tests the lemmas on all words, any content."""
from itertools import product, combinations
from math import comb
from collections import Counter, deque
def D(w): return sum(1 for a,b in zip(w,w[1:]) if (a,b)==(1,0))
def revs(w):
    return {w[:i]+tuple(reversed(w[i:j]))+w[j:] for i,j in combinations(range(len(w)+1),2) if j-i>=2}
def tras(w):
    return {w[:i]+w[j:k]+w[i:j]+w[k:] for i,j,k in combinations(range(len(w)+1),3)}
def G(p,q,k):
    if p==0: return int(k==0)
    return 0 if k==0 else comb(p-1,k-1)*comb(q+1,k)
# lemmas on ALL binary words of length <= 11
for n in range(0,12):
    N=Counter(); M=Counter()
    for w in product((0,1),repeat=n):
        d=D(w); z=w.count(0); N[z,n-z,d]+=1; M[z,n-z,D((1,)+w)]+=1
        assert d<=z and D((1,)+w)<=z and d<=n-z and D((1,)+w)<=n-z+1
        if n: assert D(w[::-1])+w[0]==d+w[-1]
        R,T=revs(w),tras(w)
        assert all(abs(D(v)-d)<=1 for v in R|T)
        if d: assert any(D(v)==d-1 for v in R&T)
        else: assert w==tuple(sorted(w))
        # moves are symmetric
        if n<=8: assert all(w in revs(v) for v in R) and all(w in tras(v) for v in T)
    for z in range(n+1):
        for k in range(n+2):
            assert N[z,n-z,k]==comb(z,k)*comb(n-z,k)
            assert M[z,n-z,k]==G(z,n-z,k)
print("lemmas ok, all words, n<=11")
for n in range(2,15):
    m=n//2; s=(0,)*m+(1,)*(n-m); prof=[]
    for mv in (revs,tras):
        d={s:0}; q=deque([s])
        while q:
            w=q.popleft()
            for v in mv(w):
                if v not in d: d[v]=d[w]+1; q.append(v)
        assert len(d)==comb(n,m) and all(d[w]==D(w) for w in d)
        c=Counter(d.values()); prof.append(c)
        assert max(c)==m and all(c[k]==comb(m,k)*comb(n-m,k) for k in range(m+1))
        far={w for w in d if d[w]==m}
        exp={(1,0)*m} if n%2==0 else {(1,0)*i+(1,)+(1,0)*(m-i) for i in range(m+1)}
        assert far==exp and len(far)==(1 if n%2==0 else (n+1)//2)
    assert prof[0]==prof[1]
    print(n,[prof[0][k] for k in range(m+1)],"ok")
