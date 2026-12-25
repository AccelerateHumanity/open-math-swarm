# traversals of Ferrers boards as op sequences: insert new max a times, then cut last c letters
from collections import Counter
from functools import lru_cache
import sys
def okA(w): # avoid 231
    return not any(w[i]<w[j] and w[k]<w[i] for i in range(len(w)) for j in range(i+1,len(w)) for k in range(j+1,len(w)))
def okB(w):
    return not any(w[i]>w[k]>w[j] for i in range(len(w)) for j in range(i+1,len(w)) for k in range(j+1,len(w)))
okA=lru_cache(None)(okA); okB=lru_cache(None)(okB)
def red(w):
    s=sorted(w); return tuple(s.index(x) for x in w)
def tops(w): return tuple(sorted(w[i] for i in range(len(w)-1) if w[i]>w[i+1]))
def ins(st,v,ok):
    r=Counter()
    for (w,rec),m in st.items():
        for p in range(len(w)+1):
            u=w[:p]+(v,)+w[p:]
            if ok(red(u)): r[(u,rec)]+=m
    return r
def cut(st,c,f):
    r=Counter()
    for (w,rec),m in st.items():
        k=len(w)-c
        r[(w[:k],rec+(f(w[k:]),))]+=m
    return r
def rec(stA,stB,v,k,n,seq,f,bad,since):
    # k = active length
    if v==n and k==0:
        a=Counter();b=Counter()
        for (w,r),m in stA.items(): a[r]+=m
        for (w,r),m in stB.items(): b[r]+=m
        bad['tot']+=1
        if a!=b:
            bad['bad']+=1
            if bad['bad']<4: print('BAD',seq,[(x,a[x],b[x]) for x in set(a)|set(b) if a[x]!=b[x]][:4])
        return
    if v<n: rec(ins(stA,v+1,okA),ins(stB,v+1,okB),v+1,k+1,n,seq+'I',f,bad,True)
    if since:
        for c in range(1,k+1):
            if v==n and c<k: continue
            rec(cut(stA,c,f),cut(stB,c,f),v,k-c,n,seq+str(c),f,bad,False)
F={'tops':tops,'tops+bots':lambda w:(tops(w),tuple(sorted(w[i+1] for i in range(len(w)-1) if w[i]>w[i+1]))),'tops+last':lambda w:(tops(w),w[-1]),'tops+set':lambda w:(tops(w),tuple(sorted(w))),'tops+first':lambda w:(tops(w),w[0])}
if __name__=='__main__':
  for n in range(1,int(sys.argv[1])+1):
    for name,f in F.items():
        s0=Counter({((),()):1}); bad=Counter()
        rec(s0,s0,0,0,n,'',f,bad,False); print(n,name,dict(bad),flush=True)
