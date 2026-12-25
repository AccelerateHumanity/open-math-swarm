import itertools, sys
from functools import lru_cache
k=int(sys.argv[1]); full=(1<<k)-1
subs=range(full+1)
# down-sets of proper subsets, given by their maximal elements
downs=set()
def gen(i,cur):
    if i==full: downs.add(frozenset(cur)); return
    gen(i+1,cur)
order=sorted(range(full),key=lambda s:bin(s).count('1'))
def rec(i,cur):
    if i==len(order): downs.add(frozenset(cur)); return
    s=order[i]; rec(i+1,cur)
    if all((s&~(1<<b)) in cur for b in range(k) if s>>b&1): rec(i+1,cur|{s})
rec(0,frozenset())
downs=[d for d in downs if d]
def width3(D):
    for t in itertools.combinations(D,3):
        if all(a&b!=a and a&b!=b for a,b in itertools.combinations(t,2)): return t
    return None
@lru_cache(None)
def bad(D,cnt):
    """adversary can force width>=3 ; returns trace or None"""
    spent=sum(1<<c for c in range(k) if cnt[c]==2)
    D=frozenset(d for d in D if d&spent==spent)
    t=width3(D)
    if t: return [('width3',t)]
    for c in range(k):
        if cnt[c]==2: continue
        if cnt[c]==0 and c and cnt[c-1]==0: continue
        nc=cnt[:c]+(cnt[c]+1,)+cnt[c+1:]
        reqs=set(d|1<<c for d in D)
        seen=set()
        for W in downs:
            opt=[]
            for R in reqs:
                if R in W: opt.append(tuple(z for z in W if z&R==R))
            key=tuple(sorted(opt))
            if key in seen: continue
            seen.add(key)
            best=None; ok=False
            for ch in itertools.product(*opt):
                r=bad(D|frozenset(ch),nc)
                if r is None: ok=True;break
                best=r
            if not ok: return [(c+1,cnt[c]+1,[''.join(str(x+1) for x in range(k) if s>>x&1) for s in W if not any(s!=z and s&z==s for z in W)])]+best
    return None
def show(r): print([ (x if x[0]!='width3' else ('width3',[''.join(str(y+1) for y in range(k) if s>>y&1) for s in x[1]])) for x in r] if r else "Adam keeps width<=2")
print("k",k); show(bad(frozenset([0]),(0,)*k))
# list by event order which orders are bad
@lru_cache(None)
def badorder(D,cnt,rest):
    spent=sum(1<<c for c in range(k) if cnt[c]==2)
    D=frozenset(d for d in D if d&spent==spent)
    t=width3(D)
    if t: return (('w',t),)
    if not rest: return None
    c=rest[0]; nc=cnt[:c]+(cnt[c]+1,)+cnt[c+1:]
    reqs=set(d|1<<c for d in D); seen=set()
    for W in downs:
        opt=[tuple(z for z in W if z&R==R) for R in reqs if R in W]; key=tuple(sorted(opt))
        if key in seen: continue
        seen.add(key)
        res=None; ok=False
        for ch in itertools.product(*opt):
            r=badorder(D|frozenset(ch),nc,rest[1:])
            if r is None: ok=True;break
            res=r
        if not ok: return ((c+1,tuple(''.join(str(x+1) for x in range(k) if s>>x&1) for s in W if not any(s!=z and s&z==s for z in W))),)+res
    return None
orders=set()
for p in set(itertools.permutations(sorted(list(range(k))*2))) if k==3 else []: orders.add(p)
if k==4:
    def perms(cnt,cur):
        if len(cur)==8: orders.add(tuple(cur)); return
        for c in range(4):
            if cnt[c]<2 and not (cnt[c]==0 and c and cnt[c-1]==0): perms(cnt[:c]+(cnt[c]+1,)+cnt[c+1:],cur+[c])
    perms((0,0,0,0),[])
orders=[o for o in orders if all(o.index(i)<o.index(i+1) for i in range(k-1))]
nb=0; pref={}
for o in sorted(orders):
    r=badorder(frozenset([0]),(0,)*k,o)
    if r: nb+=1; pref.setdefault(o[:len(r)-1],r)
print("orders",len(orders),"bad",nb)
for p,r in pref.items(): print([x+1 for x in p],[ (x if x[0]!='w' else ('width3',[''.join(str(y+1) for y in range(k) if s>>y&1) for s in x[1]])) for x in r])
