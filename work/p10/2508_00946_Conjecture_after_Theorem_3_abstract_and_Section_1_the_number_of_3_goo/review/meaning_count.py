# Independent count of 3-good partitions of [n] (smallest free element first, memo on bitmask).
import sys
from functools import lru_cache
sys.setrecursionlimit(10000)
def count(n):
    pw=[3**k for k in range(12) if 3**k<=3*n]
    @lru_cache(None)
    def f(S):
        if not S: return 1
        a=S.bit_length()-1; R=S^(1<<a); t=0   # largest free element
        for s in pw:
            r=s-a
            if r<0: continue
            if r==0: t+=f(R); continue
            if r<=n and R>>r&1: t+=f(R^(1<<r))
            for z in range(1,(r+1)//2):
                y=r-z
                if y<=n and R>>z&1 and R>>y&1: t+=f(R^(1<<z)^(1<<y))
        return t
    return f(sum(1<<i for i in range(1,n+1)))
for n in range(1,int(sys.argv[1])+1): print(n,count(n),flush=True)
