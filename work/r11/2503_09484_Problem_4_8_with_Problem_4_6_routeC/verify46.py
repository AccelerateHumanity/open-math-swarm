"""Independent check that the spider with legs 1,2,12,30 (46 vertices, max degree 4) has a connected partition
of every type.  Works on the tree itself: a rooted recursion that returns, for a given multiset, all ways of
cutting the tree; no use of the reduction in the write-up.  Second part: the reduction A<=12,B<=2,C<=1,s+A+B+C>=16."""
import sys
from functools import lru_cache
sys.setrecursionlimit(10000)
LEGS=(1,2,12,30)
def parts(n,m):
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def direct(lam):
    """legs are filled from the outside; whatever is left with the centre must be one part"""
    cnt={}
    for x in lam: cnt[x]=cnt.get(x,0)+1
    keys=sorted(cnt)
    seen=set()
    def rec(i,left):          # cut leg i, left = remaining vertices on it
        if i==4:
            rest=[k for k in keys for _ in range(cnt[k])]
            return len(rest)==1        # sizes add up automatically
        key=(i,left,tuple(cnt[k] for k in keys))
        if key in seen: return False
        seen.add(key)
        for k in keys:
            if k<=left and cnt[k]:
                cnt[k]-=1
                r=rec(i,left-k)
                cnt[k]+=1
                if r: return True
        return rec(i+1,LEGS[i+1] if i<3 else 0)
    return rec(0,LEGS[0])
def reduced(lam):
    st={(0,0,0,0)}
    for x in lam:
        new=set(st)
        for s,a,b,c in st:
            if s==0:new.add((x,a,b,c))
            if a+x<=12:new.add((s,a+x,b,c))
            if b+x<=2:new.add((s,a,b+x,c))
            if c+x<=1:new.add((s,a,b,c+x))
        st=new
    return any(s and s+a+b+c>=16 for s,a,b,c in st)
if __name__=="__main__":
    N=0;bad1=bad2=0
    for lam in parts(46,46):
        N+=1
        if not direct(lam):bad1+=1
        if not reduced(lam):bad2+=1
    print("partitions of 46:",N,"missing (direct):",bad1,"missing (reduced):",bad2)
