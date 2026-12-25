"""Independent exact check (no hashing): canonical form = min over all planar orders of the left tree
of (left shape, right tree relabelled by left position, children sorted). Trees are nested tuples."""
import sys
from collections import defaultdict
from functools import lru_cache
sys.setrecursionlimit(10000)
def shape(t): return 0 if isinstance(t,int) else tuple(sorted((shape(t[0]),shape(t[1])),key=repr))
def orders(t):
    # leaf orders of planar embeddings whose left shape is the fixed sorted embedding
    if isinstance(t,int): return [(t,)]
    a,b=t; sa,sb=repr(shape(a)),repr(shape(b))
    if sa>sb: a,b=b,a
    A,B=orders(a),orders(b)
    r=[x+y for x in A for y in B]
    if sa==sb: r+=[y+x for x in A for y in B]
    return r
def rel(t,p):
    # sorted nested form, children ordered by smallest label
    if isinstance(t,int): return p[t],p[t]
    (m,a),(k,b)=rel(t[0],p),rel(t[1],p)
    return (m,(a,b)) if m<k else (k,(b,a))
def canon(T):
    L,R=T
    return repr(shape(L)),min(repr(rel(R,{x:i for i,x in enumerate(o)})[1]) for o in orders(L))
def adds(t,x):
    yield (t,x)
    if not isinstance(t,int):
        for s in adds(t[0],x): yield (s,t[1])
        for s in adds(t[1],x): yield (t[0],s)
def dele(t,x):
    if isinstance(t,int): return None if t==x else t
    a,b=dele(t[0],x),dele(t[1],x)
    return b if a is None else a if b is None else (a,b)
cur={('0','0'):(0,0)}
N=int(sys.argv[1])
for n in range(2,N+1):
    new={}
    for L,R in cur.values():
        Rs=list(adds(R,n-1))
        for A in adds(L,n-1):
            for B in Rs: new.setdefault(canon((A,B)),(A,B))
    cur=new; d=defaultdict(list)
    for T in cur.values():
        d[tuple(sorted(canon((dele(T[0],x),dele(T[1],x))) for x in range(n)))].append(T)
    bad=[v for v in d.values() if len(v)>1]
    print(n,'classes',len(cur),'shared multidecks: group sizes',sorted(map(len,bad)),flush=True)
    if n in(5,6):
        for v in bad: print('   ',v)
