# For each past schedule, each A: sum_i a_i (b_i-b_{i+1}) >=0 ?  also grouped by set(A), and by total
import sys
from functools import lru_cache
from collections import defaultdict
n,PL,FL=map(int,sys.argv[1:4])
def step(cur):
    nx=defaultdict(int)
    for st,w in cur.items():
        occ=set(st);a=0
        for s in range(1,n+1):
            a+=1
            if s in occ: continue
            nx[st+(s,)]+=w*a;a=0
    return nx
@lru_cache(None)
def Phi(st,sch):
    if not sch: return 1
    st=st[len(st)-sch[0]:];occ=set(st);a=0;r=0
    for s in range(1,n+1):
        a+=1
        if s in occ: continue
        r+=a*Phi(st+(s,),sch[1:]);a=0
    return r
def scheds(k,L):
    if L==0: yield ();return
    for t in range(k+1):
        for r in scheds(t+1,L-1): yield (t,)+r
def fut(k):  # futures for (A;x) with |A|=k
    for L in range(1,FL+1):
        yield from scheds(k+1,L)
seen=set();cnt=[0]*4;ex=[[],[],[]]
def rec(sch,cur):
    if sch:
        # drop to windows of size k+1: (p,A)
        for k in range(0,len(next(iter(cur),()))):
            M=defaultdict(int)
            for st,w in cur.items(): M[st[len(st)-k-1:]]+=w
            As=set(st[1:] for st in M)
            for f in fut(k):
                tot=0;bs=defaultdict(int)
                for A in As:
                    fr=[x for x in range(1,n+1) if x not in A];prev=0;pa=0;v=0
                    for x in fr:
                        a=(x-prev)*M.get((x,)+A,0);prev=x
                        v+=(a-pa)*Phi(A+(x,),f);pa=a
                    tot+=v;bs[tuple(sorted(A))]+=v;cnt[3]+=1
                    if v<0:
                        cnt[0]+=1
                        if len(ex[0])<8: ex[0].append((sch,A,f,v))
                for S,v in bs.items():
                    if v<0:
                        cnt[1]+=1
                        if len(ex[1])<8: ex[1].append((sch,S,f,v))
                if tot<0: cnt[2]+=1; ex[2].append((sch,k,f,tot))
    if len(sch)<PL:
        for t in range((sch[-1]+1 if sch else 0)+1):
            if sch and t==0: continue  # restart = fresh past
            tr=defaultdict(int)
            for st,w in cur.items(): tr[st[len(st)-t:]]+=w
            nx=step(tr)
            if nx: rec(sch+(t,),nx)
rec((),{():1})
print(n,PL,FL,"perA neg",cnt[0],"perSet neg",cnt[1],"total neg",cnt[2],"of",cnt[3]);print(ex[0],ex[1],ex[2][:5],sep="\n")
