# general schedules: t_i cars present when car i arrives, window FIFO, 0<=t_{i+1}<=t_i+1
import sys, itertools
from functools import lru_cache
from collections import defaultdict
def step(cur,n):
    nx=defaultdict(int)
    for st,w in cur.items():
        occ=set(st);a=0
        for s in range(1,n+1):
            a+=1
            if s in occ: continue
            nx[st+(s,)]+=w*a;a=0
    return nx
def allcounts(n,m):
    res={}
    def rec(sch,cur):
        # cur: states after len(sch) cars, untrimmed window
        if len(sch)==m: res[sch]=sum(cur.values());return
        prev=sch[-1]+1 if sch else 0
        for t in range(prev+1):
            tr=defaultdict(int)
            for st,w in cur.items(): tr[st[len(st)-t:]]+=w
            rec(sch+(t,),step(tr,n))
    rec((),{():1})
    return res
