# Tests for preorder polytopes (2605.26916): Conj 4.2, 4.4 (via counting identities), 5.x
import itertools,sys
from math import comb,prod
def preorders(n):
    # all preorders on n labelled points, as frozenset of ideals (bitmasks)
    seen=set()
    pairs=[(i,j) for i in range(n) for j in range(n) if i!=j]
    for bits in range(1<<len(pairs)):
        r=[1<<i for i in range(n)]
        for k,(i,j) in enumerate(pairs):
            if bits>>k&1: r[j]|=1<<i   # i<=j ; r[j]=down set
        if all((r[i]|r[j])==r[j] for i in range(n) for j in range(n) if r[j]>>i&1):
            yield tuple(r)
def ideals(r):
    n=len(r); return [I for I in range(1<<n) if all((r[i]&~I)==0 for i in range(n) if I>>i&1)]
def pts(ids,n,cap):  # x>=0, x(I)<=cap(|I|)
    mx=[min(cap(bin(I).count('1')) for I in ids if I>>e&1) for e in range(n)]
    for x in itertools.product(*[range(m+1) for m in mx]):
        if all(sum(x[e] for e in range(n) if I>>e&1)<=cap(bin(I).count('1')) for I in ids if I): yield x
def canon(r):
    n=len(r);b=None
    for p in itertools.permutations(range(n)):
        s=[0]*n
        for j in range(n):
            s[p[j]]=sum(1<<p[i] for i in range(n) if r[j]>>i&1)
        s=tuple(s)
        if b is None or s<b:b=s
    return b
for n in range(1,5):
    cl=set(canon(r) for r in preorders(n)); bad=[0]*6
    for r in cl:
        ids=ideals(r); full=(1<<n)-1; dual=[full&~I for I in ids]
        def nab(ids,k,l): return sum(prod(comb(y+k-1,y) for y in x) for x in pts(ids,n,lambda s:l*s))
        for k in range(1,4):
            for l in range(1,4):
                if nab(ids,k,l)!=nab(dual,l,k): bad[0]+=1
        mx=[c for c in pts(dual,n,lambda s:s) if sum(c)==n]
        for l in range(1,4):
            if nab(ids,1,l)!=sum(prod(comb(l+1,c) for c in x) for x in mx): bad[1]+=1
        def N(ids):
            d={}
            for x in pts(ids,n,lambda s:s):
                S=sum(1<<e for e in range(n) if x[e]); d[S]=d.get(S,0)+1
            return d
        A,B=N(ids),N(dual)
        if any(A.get(S,0)!=B.get(full&~S,0) for S in range(1<<n)): bad[2]+=1
        h=[sum(v for S,v in A.items() if bin(S).count('1')==i) for i in range(n+1)]
        if h!=h[::-1]: bad[3]+=1
    print(n,len(cl),bad,flush=True)
