"""Independent check of maxv for n=2: all gluings (24^5 per matching is too many, so partitions are grown gluing by gluing)."""
from itertools import permutations
from tri import *
def canon(par): 
    m={};return tuple(m.setdefault(x,len(m)) for x in par)
def run(n):
    facets=[(s,i) for s in range(n) for i in range(5)]
    from functools import lru_cache
    @lru_cache(None)
    def rec(left,part,conn):
        if not left: return max(part)+1 if len(set(conn))==1 else -1
        a=left[0];best=-1
        for b in left[1:]:
            rest=tuple(x for x in left[1:] if x!=b)
            A=[5*a[0]+x for x in range(5) if x!=a[1]];B=[5*b[0]+x for x in range(5) if x!=b[1]]
            c2=tuple(conn[b[0]] if x==conn[a[0]] else x for x in conn)
            for q in {canon_merge(part,A,[B[i] for i in p]) for p in permutations(range(4))}:
                best=max(best,rec(rest,q,c2))
        return best
    def canon_merge(part,A,B):
        p=list(part)
        for x,y in zip(A,B):
            u,v=p[x],p[y]
            if u!=v: p=[u if z==v else z for z in p]
        return canon(p)
    return rec(tuple(facets),tuple(range(5*n)),tuple(range(n)))
print("n=2 brute force max f_0 =",run(2))
