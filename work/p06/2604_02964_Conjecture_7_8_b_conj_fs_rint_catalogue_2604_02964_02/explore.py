import sys
from functools import lru_cache
from itertools import combinations
def runs(x):
    r=[[x[0]]]
    for a in x[1:]:
        if a<r[-1][-1]: r[-1].append(a)
        else: r.append([a])
    return r
def boolean(c):
    n=len(c)
    for i in range(n):
        for j in range(i+1,n):
            if c[j]<c[i]:
                for k in range(j+1,n):
                    if c[k]<c[j]: return False
            else:
                if sum(1 for k in range(j+1,n) if c[k]<c[i])>1:
                    s=[c[k] for k in range(j+1,n) if c[k]<c[i]]
                    if any(s[a]<s[b] for a in range(len(s)) for b in range(a+1,len(s))): return False
    return True
def ok(x): return boolean([a for r in runs(x) for a in r[::-1]])
@lru_cache(None)
def ch(x): 
    out=[]
    for v in range(len(x)+1):
        y=(v,)+tuple(a+(a>=v) for a in x)
        if ok(y): out.append((v,y))
    return out
@lru_cache(None)
def sig(x,d):
    if d==0: return 0
    return tuple(sorted((v==0,sig(y,d-1)) for v,y in ch(x)))
if __name__=="__main__":
    lev=[(0,)]
    for n in range(1,8):
        print(n,len(lev)); 
        cl={}
        if n<=7:
            for x in lev: cl.setdefault(sig(x,3),[]).append(x)
            print('  classes',len(cl))
            if n in(3,4,5,6):
                for s,v in cl.items(): print('   ',len(v),len(ch(v[0])),[(a) for a,_ in ch(v[0])],v[:5])
        lev=[y for x in lev for _,y in ch(x)]
