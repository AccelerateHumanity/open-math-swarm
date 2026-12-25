"""Enumerate generalized numerical monoids T in N^d by genus and test Conjecture 1.9
directly from the definitions (children: remove a minimal generator from T)."""
from itertools import product
def dec(T,a):
    # a in T is a sum of two nonzero elements of T (T given by its hole set)
    for b in product(*[range(x+1) for x in a]):
        c=tuple(x-y for x,y in zip(a,b))
        if any(b) and any(c) and b not in T and c not in T: return True
    return False
def test(H,d):
    k=1+max(max(h) for h in H)          # least k with all a, max a>=k, in T
    box=list(product(range(k),repeat=d))
    cM=len(box); nM=sum(a not in H for a in box)
    D=[a for a in box if any(all(x<=y for x,y in zip(a,h)) for h in H)]
    c=len(D); n=sum(a not in H for a in D)
    assert n>0 and cM*n<=nM*c, H
    if tuple([k-1]*d) in H: assert (c,n)==(cM,nM)
    return cM*n<nM*c
for d,G in ((1,12),(2,7),(3,5),(4,4)):
    level={frozenset()}; tot=strict=0
    for g in range(1,G+1):
        new=set()
        for H in level:
            m=2*(1+max([max(h) for h in H],default=0))
            for a in product(range(m),repeat=d):
                if any(a) and a not in H and not dec(H,a): new.add(H|{a})
        level=new; tot+=len(level); strict+=sum(test(H,d) for H in level)
        print("d",d,"genus",g,"monoids",len(level),flush=True)
    print("d",d,"total",tot,"strict inequality in",strict)
