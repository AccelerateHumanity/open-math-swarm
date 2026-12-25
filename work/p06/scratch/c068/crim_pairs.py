"""CRIM on run-pair lists. For 'covered' partitions with even k that are not even-even hooks list options with misere value 1,
and look for simple families of misere-value-1 positions. Also normal Grundy values of staircases by options."""
import sys
from functools import lru_cache
from collections import Counter
sys.setrecursionlimit(100000)
def opts(p):
    out=[]
    for i,(a,b) in enumerate(p):
        # delete a row of block i; delete column of block i
        if a>1: out.append((('r',i),p[:i]+((a-1,b),)+p[i+1:]))
        elif i==0: out.append((('r',i),p[1:]))
        else: out.append((('r',i),p[:i-1]+((p[i-1][0],p[i-1][1]+b),)+p[i+1:]))
        if b>1: out.append((('c',i),p[:i]+((a,b-1),)+p[i+1:]))
        elif i==len(p)-1: out.append((('c',i),p[:-1]))
        else: out.append((('c',i),p[:i]+((a+p[i+1][0],p[i+1][1]),)+p[i+2:]))
    return out
def mex(s):
    m=0
    while m in s: m+=1
    return m
@lru_cache(None)
def gm(p): return 1 if not p else mex({gm(q) for _,q in opts(p)})
@lru_cache(None)
def gn(p): return mex({gn(q) for _,q in opts(p)})
def A(x): return x[0]==1 and x[1]%2
def B(x): return x[1]==1 and x[0]%2
def comps(k,mx):  # covered lists: j A-good then B-good
    import itertools
    odd=range(1,mx+1,2); S=set()
    for j in range(k+1):
        for v in itertools.product(odd,repeat=k):
            S.add(tuple((1,x) for x in v[:j])+tuple((x,1) for x in v[j:]))
    return S
if __name__=="__main__":
    tot=0; fail=[]
    for k,mx in ((2,13),(4,5),(6,3)):
        fam=Counter(); n=0; un=0
        for p in sorted(comps(k,mx)):
            if k==2 and A(p[0]) and B(p[1]): continue
            n+=1
            w=[(m,q) for m,q in opts(p) if gm(q)==1]
            if not w or gn(p)!=0: fail.append(p)
            fam[len(w)]+=1
            if n%max(1,{2:4,4:60,6:200}[k])==0: print(p,w,flush=True)
        print("k",k,"lists",n,"#options of misere value 1:",dict(fam),flush=True)
    print("failures",fail[:5])
    print("staircase normal",[gn(((1,1),)*i) for i in range(1,12)])
    for n in (7,9,11): print(n,sorted(Counter(gn(q) for _,q in opts(((1,1),)*n)).items()),[(m,gn(q)) for m,q in opts(((1,1),)*n)])
