from functools import lru_cache
import sys
sys.setrecursionlimit(10000)
NEG={1:-1,-1:1,0:0}
@lru_cache(None)
def v(R,me,opp,first):
    if not R: return (me>opp)-(opp>me)
    if me+sum(R)<opp: return -1
    b=-1
    for x in R:
        Q=tuple(y for y in R if y!=x)
        if first or me+x>=opp: r=-v(Q,opp,me+x,False)
        else: r=v(Q,me+x,opp,False)
        b=max(b,r)
        if b==1: break
    return b
for N in range(0,14):
    R=tuple(range(1,N+1))
    print(N,"T even" if N*(N+1)//2%2==0 else "T odd",{1:"win",0:"draw",-1:"loss"}[v(R,0,0,True)],flush=True); v.cache_clear()
