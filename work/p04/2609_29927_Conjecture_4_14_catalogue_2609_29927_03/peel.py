from common import *
import sys
d=int(sys.argv[1]);show=len(sys.argv)>2
from collections import defaultdict
cols=defaultdict(list)
for pi in maxmin(d): cols[len(pi)].append(pi[::-1]) # heavy first
rows=defaultdict(list)
for ch in nested(d):
    R=rankfn(d,ch); rows[R[-1]].append((ch,R))
def flatchain(R,c):
    T=0
    for j,b in enumerate(c):
        U=T|mask(b)
        if R[U]!=j+1 or any(R[T|1<<(e-1)]!=j+1 for e in b): return 0
        T=U
    return 1
for r in cols:
    ent=[{j for j,c in enumerate(cols[r]) if flatchain(R,c)} for ch,R in rows[r]]
    alive=set(range(len(ent)));n=len(cols[r]);assert n==len(ent)
    rd=0;done=0
    while True:
        one=[i for i in alive if len(ent[i])==1]
        if not one: break
        rd+=1
        kill=set()
        for i in one:
            j=next(iter(ent[i]))
            if j in kill: continue
            kill.add(j);alive.discard(i);done+=1
            if show: print(r,rd,rows[r][i][0],cols[r][j])
        for i in alive: ent[i]-=kill
    print("d",d,"rank",r,"peeled",done,"of",n,"rounds",rd)
