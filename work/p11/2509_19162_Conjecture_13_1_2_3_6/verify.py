"""BFS check of Conjecture 13 (1),(2),(3),(6) of arXiv:2509.19162, and of the lemma dist = #'10'."""
from math import comb
import sys
def rev(w):
    n=len(w)
    for i in range(n):
        for j in range(i+2,n+1): yield w[:i]+w[i:j][::-1]+w[j:]
def tra(w):
    n=len(w)
    for i in range(n):
        for j in range(i+1,n):
            for k in range(j+1,n+1): yield w[:i]+w[j:k]+w[i:j]+w[k:]
def bfs(n,g):
    s='0'*(n//2)+'1'*(n-n//2); d={s:0}; L=[s]
    for w in L:
        for v in g(w):
            if v not in d: d[v]=d[w]+1; L.append(v)
    return d
for n in range(2,int(sys.argv[1])+1):
    m,q=n//2,n-n//2
    for name,g in(('reversals',rev),('transposons',tra)):
        d=bfs(n,g)
        assert len(d)==comb(n,m)
        assert all(d[w]==w.count('10') for w in d)
        a=[0]*(m+1)
        for x in d.values(): a[x]+=1
        assert a==[comb(m,k)*comb(q,k) for k in range(m+1)]
        far={w for w in d if d[w]==m}
        assert far==({'10'*m} if n%2==0 else {'10'*i+'1'+'10'*(m-i) for i in range(m+1)})
        # mode, printed as floor((n+1)/4), and symmetry for even n
        assert a[(n+1)//4]==max(a)
        print(n,name,a,'ok',flush=True)
