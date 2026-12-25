"""Check of Conjecture 3.1 of arXiv:2312.07716 for n<=7, and of the key lemma of the proof."""
from itertools import permutations
def rels(l,up):
    n=len(l); r=set()
    for i in range(n-1):
        a,b=l[i],l[i+1]
        r.add((a,b) if (i%2==0)==up else (b,a))
    return frozenset(r)
def linext(n,r):
    pred={v:{a for a,b in r if b==v} for v in range(n)}
    def go(w,used):
        if len(w)==n: yield tuple(w); return
        for v in range(n):
            if v not in used and pred[v]<=used:
                yield from go(w+[v],used|{v})
    yield from go([],frozenset())
def dirs(n,ws):
    """forced position pairs (c,d): w(c)<w(d) for every linear extension w"""
    F={(c,d) for c in range(n) for d in range(n) if c!=d}
    for w in ws:
        F={(c,d) for c,d in F if w[c]<w[d]}
    return F
for n in range(1,8):
    Z={rels(l,u) for l in permutations(range(n)) for u in (0,1)}
    hits=0; bad=0; iso_fail=0
    for r in Z:
        ws=list(linext(n,r)); F=dirs(n,ws)
        touched={x for p in F for x in p}
        if n>=5:                       # key lemma: some position lies in no forced pair
            if len(touched)==n: iso_fail+=1
            k=len({a for a,b in r}); t=k if n-k>=3 else k-1
            if t in touched: iso_fail+=1
            continue
        inv=set()
        for w in ws:
            v=[0]*n
            for i,x in enumerate(w): v[x]=i
            inv.add(tuple(v))
        # a poset Q with L(Q)=inv must be the intersection of the orders in inv
        q=frozenset((a,b) for a in range(n) for b in range(n) if a!=b and all(w.index(a)<w.index(b) for w in inv))
        if q in Z and set(linext(n,q))==inv:
            hits+=1
            c=lambda s: frozenset((n-1-a,n-1-b) for a,b in s); d=lambda s: frozenset((b,a) for a,b in s)
            if q not in (r,c(r),d(r),c(d(r))): bad+=1
    print(n,"zigzags",len(Z),"inverse also zigzag",hits,"counterexamples",bad,"key lemma failures",iso_fail)
