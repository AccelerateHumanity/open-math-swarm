# exact: mpf_{m,n}(t) by DP on the ordered list of occupied spots
import sys
from collections import defaultdict
def seq(n,t,M):
    cur={():1}; out=[1]
    for i in range(M):
        nx=defaultdict(int)
        for st,w in cur.items():
            occ=set(st); a=0
            for s in range(1,n+1):
                a+=1
                if s in occ: continue
                ns=(st+(s,))
                if len(ns)>t: ns=ns[1:] if t>0 else ()
                nx[ns]+=w*a; a=0
        cur=nx; out.append(sum(cur.values()))
    return out
