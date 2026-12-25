"""Independent recheck (written from the definitions, bitmask sets, DP over sets of facets)."""
from itertools import combinations
def m(s): return sum(1<<int(c) for c in s)
def name(x): return ''.join(str(i) for i in range(12) if x>>i&1)
def pc(x): return bin(x).count('1')
def closure(fs,n):
    return {x for x in range(1<<n) if pc(x)<=1 or any(x&~f==0 for f in fs)}
def up(H,n): return H|{x|1<<p for x in H for p in range(n) if not x>>p&1}
def facets(H,n): return sorted(x for x in H if not any(x|1<<p in H for p in range(n) if not x>>p&1))
def step(prev,b):
    """I(b) pure of dimension |b|-2 (vacuous if |b|<2), directly from all faces."""
    if pc(b)<2: return True
    I={x for x in range(b+1) if x&~b==0 and any(x&~q==0 for q in prev)}
    return all(pc(x)==pc(b)-1 for x in I if not any(x!=y and x&~y==0 for y in I))
def is_shelling(o): return all(step(o[:k],o[k]) for k in range(1,len(o)))
def shellable(F):
    """exact: set of all reachable subsets of facets, every order allowed."""
    t=len(F); reach={0}; layer={0}; cache={}
    for _ in range(t):
        new=set()
        for S in layer:
            prev=[F[i] for i in range(t) if S>>i&1]
            for k in range(t):
                if not S>>k&1 and S|1<<k not in new and (not prev or step(prev,F[k])): new.add(S|1<<k)
        layer=new
    return bool(layer)
def report(tag,fs,n,full=True):
    H=closure([m(f) for f in fs],n); U=up(H,n); F=facets(U,n)
    assert all(x&~(1<<p) in U for x in U for p in range(n))
    print(tag,'facets H:',[name(x) for x in facets(H,n)],'H shellable (all orders):',shellable(facets(H,n)))
    print('   given order is a shelling:',is_shelling([m(f) for f in fs]))
    print('   facets H^up:',len(F),[name(x) for x in F]); 
    e=m('45'); print('   45 in H:',e in H,' facets of H^up containing 45:',[name(x) for x in F if x&e==e])
    if full: print('   H^up shellable (all orders):',shellable(F))
report('strip',['015','012','023','234'],6)
report('3 facets',['0123','234','015'],6)
report('n=7 pure',['015','012','023','234','026'],7,False)
# sanity: the source's Example 3.10 (relabelled 1..5 -> 0..4): H not shellable, H^up shellable
report('Ex 3.10',['012','234'],5)
