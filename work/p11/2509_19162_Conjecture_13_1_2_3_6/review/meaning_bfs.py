"""Independent check of the literal Lean statement against the permutation-generator definition.
States are 0/1 vectors with floor(n/2) zeros.  Generators act as permutations of positions
(the paper's Schreier graph); Lean's move relation is evaluated separately on words."""
from math import comb
from itertools import combinations
def gens(n):
    R=[];T=[]
    I=list(range(n))
    for i in range(n):
        for j in range(i+2,n+1): R.append(I[:i]+I[i:j][::-1]+I[j:])
    for i in range(n):
        for j in range(i+1,n):
            for k in range(j+1,n+1): T.append(I[:i]+I[j:k]+I[i:j]+I[k:])
    return {'rev':R,'trans':T}
def bfs(s,G):
    d={s:0};f=[s]
    while f:
        g=[]
        for w in f:
            for p in G:
                v=tuple(w[i] for i in p)
                if v not in d: d[v]=d[w]+1; g.append(v)
        f=g
    return d
def lean_moves(w,kind):
    n=len(w);out=set()
    if kind=='rev':
        for a in range(n+1):
            for b in range(a+2,n+1): out.add(w[:a]+w[a:b][::-1]+w[b:])
    else:
        for a in range(n+1):
            for b in range(a+1,n+1):
                for c in range(b+1,n+1): out.add(w[:a]+w[b:c]+w[a:b]+w[c:])
    return out-{w}
for n in range(0,14):
    m=n//2;s=(0,)*m+(1,)*(n-m);gr={}
    for kind,G in gens(n).items():
        d=bfs(s,G)
        assert len(d)==comb(n,m)                       # connected
        if n<=9:
            for w in d:
                N=lean_moves(w,kind)
                assert N=={tuple(w[i] for i in p) for p in G}-{w}
                assert all(w in lean_moves(v,kind) for v in N)   # symmetric
        a=[0]*(max(d.values())+1)
        for v in d.values(): a[v]+=1
        assert a==[comb(m,k)*comb(n-m,k) for k in range(m+1)]
        far={w for w,v in d.items() if v==max(d.values())}
        alt=(1,0)
        exp={alt*m} if n%2==0 else {alt*i+(1,)+alt*(m-i) for i in range(m+1)}
        assert far==exp and len(exp)==(1 if n%2==0 else (n+1)//2)
        gr[kind]=a
    assert gr['rev']==gr['trans']
    print(n,gr['rev'],'ok',flush=True)
