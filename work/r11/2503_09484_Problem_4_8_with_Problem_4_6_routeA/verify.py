# Exact check of S(1,c,b,a) against EVERY partition of n (independent of sieve.cpp).
# Spider = centre v + legs. The part with v leaves on each leg an outer segment, tiled by other parts.
import sys
from functools import lru_cache
def parts(n,m):
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def ok(legs,lam):
    """Choose centre part; put others on legs, total length on each leg <= its length."""
    n=sum(legs)+1
    for s in set(lam):
        rest=list(lam); rest.remove(s)
        states={(0,)*len(legs)}
        for p in rest:
            states={t[:i]+(t[i]+p,)+t[i+1:] for t in states for i in range(len(legs)) if t[i]+p<=legs[i]}
            if not states: break
        if states: return True
    return False
def missing(legs):
    n=sum(legs)+1
    return [l for l in parts(n,n) if not ok(legs,l)]
if __name__=="__main__":
    # sanity: known examples of Tom
    print("S(6,4,1,1)",missing((1,1,4,6)),"S(12,10,1,1)",len(missing((1,1,10,12))),"S(5,3,2)",missing((2,3,5)),flush=True)
    for legs in [(1,2,12,15),(1,2,12,16)]:
        m=missing(legs); print(legs,"n =",sum(legs)+1,"partitions",sum(1 for _ in parts(sum(legs)+1,99)),"missing",m[:5],len(m),flush=True)
