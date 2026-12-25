"""All complexes on n<=5 vertices up to isomorphism; every facet order allowed (no rearrangement lemma)."""
import io,contextlib,sys
from itertools import permutations
from functools import lru_cache
with contextlib.redirect_stdout(io.StringIO()): from proof_recheck import up,facets,pc,shellable
sh=lru_cache(None)(lambda F: shellable(list(F)))
for n in range(1,6):
    sets=sorted((x for x in range(1<<n) if pc(x)>=2),key=pc)
    perms=[[sum(1<<p[i] for i in range(n) if x>>i&1) for x in range(1<<n)] for p in permutations(range(n))]
    base=frozenset(x for x in range(1<<n) if pc(x)<=1)
    canon=lambda H: min(sum(1<<q[x] for x in H) for q in perms)
    seen={canon(base):base}; todo=[base]
    while todo:
        H=todo.pop()
        for x in sets:
            if x not in H and all(x&~(1<<i) in H for i in range(n) if x>>i&1):
                K=H|{x}; c=canon(K)
                if c not in seen: seen[c]=K; todo.append(K)
    s=[H for H in seen.values() if sh(tuple(facets(H,n)))]
    bad=[H for H in s if not sh(tuple(facets(up(H,n),n)))]
    print(n,'complexes',len(seen),'shellable',len(s),'shellable with H^up not shellable',len(bad),flush=True)
