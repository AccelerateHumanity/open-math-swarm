# Independent check of the DP: enumerate all plane trees (rooted at an internal vertex), n<=13, any K; compare max leaves.
from functools import lru_cache
from verify import build,cyc
import sys
@lru_cache(None)
def forests(n,k):  # k trees total n vertices
    if k==0: return [''] if n==0 else []
    return [a+b for m in range(1,n-k+2) for a in trees(m) for b in forests(n-m,k-1)]
@lru_cache(None)
def trees(n):
    return ['.'] if n==1 else ['('+f+')' for k in range(2,n) for f in forests(n-1,k)]
for K in (4,5,6,7):
  print(K,[(n,max((s.count('.') for k in range(3,n) for s in forests(n-1,k) if cyc(build(s)[1],K)==0),default=0)) for n in range(4,14)],flush=True)
