"""Sanity test of the key injection on known mutable lattices (cubes, polygons, weak orders, Tamari).
For each lattice on the graph: every flip at an atom is a locally mutable lattice, and for atoms b != b' (both != a)
no cover of a lies below both a v b and a v b'."""
import itertools, sys
def closure(n,cov):
    up=[1<<i for i in range(n)]
    order=[];indeg=[0]*n;out=[[] for _ in range(n)]
    for x,y in cov: out[x].append(y);indeg[y]+=1
    st=[i for i in range(n) if indeg[i]==0]
    while st:
        x=st.pop();order.append(x)
        for y in out[x]:
            indeg[y]-=1
            if indeg[y]==0: st.append(y)
    assert len(order)==n
    for x in reversed(order):
        for y in out[x]: up[x]|=up[y]
    return up
def le(up,x,y): return up[x]>>y&1
def join(up,n,x,y):
    c=up[x]&up[y]
    for z in range(n):
        if c>>z&1 and up[z]==c: return z
    return None
def flip(cov,up,a):
    return frozenset((y,x) if (not le(up,a,x)) and le(up,a,y) else (x,y) for x,y in cov)
def test(name,n,cov):
    seen={frozenset(cov)};todo=[frozenset(cov)];deg=None;steps=0
    while todo:
        c=todo.pop();up=closure(n,c)
        full=(1<<n)-1
        z=next((i for i in range(n) if up[i]==full),None)
        t=next((i for i in range(n) if all(le(up,j,i) for j in range(n))),None)
        if z is None or t is None or any(join(up,n,x,y) is None for x in range(n) for y in range(x)): return print(name,"not mutable: non-lattice")
        at=[y for x,y in c if x==z]; co=[x for x,y in c if y==t]
        ac=lambda a,b: all(le(up,a,x)!=le(up,x,b) for x in range(n))
        if not all(any(ac(a,b) for b in co) for a in at) or not all(any(ac(a,b) for a in at) for b in co): return print(name,"not locally mutable")
        for a in at:
            cs=[y for x,y in c if x==a]
            sets=[{k for k in cs if le(up,k,join(up,n,a,b))} for b in at if b!=a]
            for s in sets: assert s
            for s,r in itertools.combinations(sets,2): assert not (s&r)
            steps+=1
            d=flip(c,up,a)
            if d not in seen: seen.add(d);todo.append(d)
    ds={sum(v in e for e in cov) for v in range(n)}
    print(name,"mutable; orders",len(seen),"flips",steps,"degrees",ds); assert len(ds)==1
def frm(elts,covers):
    ix={e:i for i,e in enumerate(elts)}
    return len(elts),[(ix[x],ix[y]) for x in elts for y in covers(x)]
def weak(n):
    P=list(itertools.permutations(range(n)))
    return frm(P,lambda p:[p[:i]+(p[i+1],p[i])+p[i+2:] for i in range(n-1) if p[i]<p[i+1]])
def trees(n):
    return [None] if n==0 else [(l,r) for k in range(n) for l in trees(k) for r in trees(n-1-k)]
def rot(t):
    if t is None: return
    l,r=t
    if l is not None: yield (l[0],(l[1],r))
    for x in rot(l): yield (x,r)
    for x in rot(r): yield (l,x)
for k in range(1,5): test("cube%d"%k,*frm(list(itertools.product((0,1),repeat=k)),lambda x:[x[:i]+(1,)+x[i+1:] for i in range(len(x)) if x[i]==0]))
for p,q in [(1,1),(1,3),(2,4),(3,3)]:
    n=p+q+2; A=[0]+list(range(2,2+p))+[1]; B=[0]+list(range(2+p,n))+[1]
    test("polygon%d,%d"%(p,q),n,[*zip(A,A[1:]),*zip(B,B[1:])])
test("weak S3",*weak(3)); test("weak S4",*weak(4))
for n in (3,4,5): test("Tamari T%d"%n,*frm(trees(n),lambda t:list(rot(t))))
